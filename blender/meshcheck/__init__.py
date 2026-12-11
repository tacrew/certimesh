"""Mesh Check (exact): the meshcheck checks for the active mesh object.

The mesh is checked as Blender triangulates it (`loop_triangles`), with vertex coordinates
taken exactly (Blender stores float32; every float32 is a double, so nothing is rounded).
Results name Blender's own elements: polygon, edge and vertex indices, all 0-based.

Two checkers run: the proved one (Lean, bundled as a program) gives the verdict, the fast one
(Rust) the summary and locations, and the two must agree.

For language models that build models in Blender (through any MCP server or tool that runs
Python in Blender), and for scripts:

    bpy.ops.mesh.meshcheck_feedback()            # prints: the active object, OK or each
                                                 # problem and where it is
    bpy.ops.mesh.meshcheck_feedback(all=True)    # every visible mesh object, then which
                                                 # of them touch, overlap or nest

The functions themselves (`feedback`, `feedback_all`, `check_object`, `between_objects`) are in
this module, whose name depends on the repository the extension came from, e.g.
`bl_ext.blender_org.meshcheck` or `bl_ext.user_default.meshcheck`.
"""

import bpy

from . import checkers, locate
from .between import between_objects
from .checkers import check_object
from .feedback import feedback, feedback_all

__all__ = ["check_object", "feedback", "feedback_all", "between_objects"]

# Results per object name, for the panel and the select operators.
_results: dict[str, dict] = {}

# Problems listed in the panel, each with a button that shows it.
PANEL_PROBLEMS = 20


class MESHCHECK_OT_check(bpy.types.Operator):
    """Check the active mesh exactly: indices, degenerate faces, edges, orientation,
    watertightness, self-intersections, pinched vertices and outward-facing normals"""

    bl_idname = "mesh.meshcheck_check"
    bl_label = "Check Mesh"
    bl_options = {"REGISTER"}

    use_modifiers: bpy.props.BoolProperty(
        name="Apply Modifiers", description="Check the mesh with its modifiers applied", default=False
    )
    verify: bpy.props.BoolProperty(
        name="Proved Checker",
        description="Also run the proved checker (Lean) and take its verdict; slower on large meshes",
        default=True,
    )

    @classmethod
    def poll(cls, context):
        o = context.active_object
        return o is not None and o.type == "MESH"

    def execute(self, context):
        o = context.active_object
        if o.mode == "EDIT":
            o.update_from_editmode()
        try:
            r = checkers.check_object(o, use_modifiers=self.use_modifiers,
                                  depsgraph=context.evaluated_depsgraph_get(), verify=self.verify)
        except (ValueError, RuntimeError, OSError) as e:
            self.report({"ERROR"}, str(e))
            return {"CANCELLED"}
        _results[o.name] = r
        if r["proved"] and not r["proved"]["agrees"]:
            print(f"meshcheck: {o.name}: {checkers.proved_line(r)}")
        self.report({"INFO"} if checkers.ok(r) else {"WARNING"}, checkers.summary(r))
        for area in context.screen.areas if context.screen else []:
            area.tag_redraw()
        return {"FINISHED"}


class MESHCHECK_OT_select(bpy.types.Operator):
    """Select the elements that break this check (in Edit Mode)"""

    bl_idname = "mesh.meshcheck_select"
    bl_label = "Select"
    bl_options = {"REGISTER", "UNDO"}

    kind: bpy.props.EnumProperty(items=[(k, k, "") for k in checkers.KINDS])

    @classmethod
    def poll(cls, context):
        o = context.active_object
        return o is not None and o.type == "MESH" and o.name in _results

    def execute(self, context):
        o = context.active_object
        n = locate.select(o, _results[o.name], self.kind)
        self.report({"INFO"}, f"selected {n}")
        return {"FINISHED"}


class MESHCHECK_OT_show(bpy.types.Operator):
    """Select this problem's elements and turn the 3D views to it"""

    bl_idname = "mesh.meshcheck_show"
    bl_label = "Show Problem"
    bl_options = {"REGISTER", "UNDO"}

    index: bpy.props.IntProperty(min=0)

    @classmethod
    def poll(cls, context):
        o = context.active_object
        return o is not None and o.type == "MESH" and o.name in _results

    def execute(self, context):
        o = context.active_object
        r = _results[o.name]
        problems = r["summary"]["problems"]
        if self.index >= len(problems):
            return {"CANCELLED"}
        locate.show_problem(context, o, r, self.index)
        self.report({"INFO"}, problems[self.index]["message"])
        return {"FINISHED"}


class MESHCHECK_OT_feedback(bpy.types.Operator):
    """Print what is wrong with the active mesh object (or all visible ones) and where, in
    world coordinates: text meant for a language model or a script"""

    bl_idname = "mesh.meshcheck_feedback"
    bl_label = "Mesh Check Feedback"
    bl_options = {"REGISTER"}

    all: bpy.props.BoolProperty(name="All Objects", description="Every visible mesh object", default=False)
    use_modifiers: bpy.props.BoolProperty(name="Apply Modifiers", default=True)
    verify: bpy.props.BoolProperty(name="Proved Checker", default=True)

    def execute(self, context):
        if self.all:
            text = feedback_all(use_modifiers=self.use_modifiers, verify=self.verify)
        else:
            text = feedback(use_modifiers=self.use_modifiers, verify=self.verify)
        print(text)
        self.report({"INFO"}, text.split("\n")[0])
        return {"FINISHED"}


class MESHCHECK_PT_panel(bpy.types.Panel):
    bl_label = "Mesh Check"
    bl_space_type = "VIEW_3D"
    bl_region_type = "UI"
    bl_category = "Mesh Check"

    def draw(self, context):
        layout = self.layout
        o = context.active_object
        layout.operator(MESHCHECK_OT_check.bl_idname)
        if o is None or o.name not in _results:
            return
        r = _results[o.name]
        layout.label(text=checkers.summary(r), icon="CHECKMARK" if checkers.ok(r) else "ERROR")
        p = r["proved"]
        if p is None:
            note = r.get("proved_note", "")
            layout.label(text="Fast checker only" + (": proof out of time" if "finish" in note else ""),
                         icon="INFO")
        elif p["agrees"]:
            layout.label(text="Verified by the proved checker", icon="LOCKED")
        else:
            layout.label(text="Checkers disagree: trust the proved one", icon="CANCEL")
        col = layout.column(align=True)
        for kind, label, count in checkers.rows(r):
            row = col.row(align=True)
            row.label(text=f"{label}: {count}", icon="CHECKMARK" if count == 0 else "X")
            if count:
                row.operator(MESHCHECK_OT_select.bl_idname, text="", icon="RESTRICT_SELECT_OFF").kind = kind
        problems = r["summary"]["problems"]
        if problems:
            box = layout.box()
            box.label(text=f"Where ({len(problems)})", icon="VIEWZOOM")
            col = box.column(align=True)
            for i, p in enumerate(problems[:PANEL_PROBLEMS]):
                row = col.row(align=True)
                row.label(text=f"{p['check']}. {locate.problem_label(p)}")
                row.operator(MESHCHECK_OT_show.bl_idname, text="", icon="ZOOM_SELECTED").index = i
            if len(problems) > PANEL_PROBLEMS:
                col.label(text=f"… {len(problems) - PANEL_PROBLEMS} more (see Mesh Check Feedback)")


def menu(self, context):
    self.layout.operator(MESHCHECK_OT_check.bl_idname)


classes = (MESHCHECK_OT_check, MESHCHECK_OT_select, MESHCHECK_OT_show, MESHCHECK_OT_feedback,
           MESHCHECK_PT_panel)


def register():
    for c in classes:
        bpy.utils.register_class(c)
    bpy.types.VIEW3D_MT_object.append(menu)


def unregister():
    bpy.types.VIEW3D_MT_object.remove(menu)
    for c in reversed(classes):
        bpy.utils.unregister_class(c)
    _results.clear()
