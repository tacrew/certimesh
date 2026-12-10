"""Mesh Check (exact): the meshcheck checks for the active mesh object.

The mesh is checked as Blender triangulates it (`loop_triangles`), with vertex coordinates
taken exactly (Blender stores float32; every float32 is a double, so nothing is rounded).
Results name Blender's own elements: polygon, edge and vertex indices, all 0-based.

For language models that build models in Blender (through any MCP server or tool that runs
Python in Blender), and for scripts:

    import meshcheck_blender as mc
    print(mc.feedback())          # the active object: OK, or each problem and where it is
    print(mc.feedback_all())      # every visible mesh object
    mc.check_object(obj)          # the full result as a dict

`meshcheck_blender` is this add-on, registered under that short name while it is enabled
(its own module path depends on the repository it was installed from).
"""

import sys

import bpy

from . import core

check_object = core.check_object
feedback = core.feedback
feedback_all = core.feedback_all

ALIAS = "meshcheck_blender"

# Results per object name, for the panel and the select operators.
_results: dict[str, dict] = {}


class MESHCHECK_OT_check(bpy.types.Operator):
    """Check the active mesh exactly: indices, degenerate faces, edges, orientation,
    watertightness, self-intersections, pinched vertices and outward-facing normals"""

    bl_idname = "mesh.meshcheck_check"
    bl_label = "Check Mesh"
    bl_options = {"REGISTER"}

    use_modifiers: bpy.props.BoolProperty(
        name="Apply Modifiers", description="Check the mesh with its modifiers applied", default=False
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
            r = core.check_object(o, use_modifiers=self.use_modifiers, depsgraph=context.evaluated_depsgraph_get())
        except ValueError as e:
            self.report({"ERROR"}, str(e))
            return {"CANCELLED"}
        _results[o.name] = r
        self.report({"INFO"} if r["ok"] else {"WARNING"}, core.summary(r))
        for area in context.screen.areas if context.screen else []:
            area.tag_redraw()
        return {"FINISHED"}


class MESHCHECK_OT_select(bpy.types.Operator):
    """Select the elements that break this check (in Edit Mode)"""

    bl_idname = "mesh.meshcheck_select"
    bl_label = "Select"
    bl_options = {"REGISTER", "UNDO"}

    kind: bpy.props.EnumProperty(items=[(k, k, "") for k in core.KINDS])

    @classmethod
    def poll(cls, context):
        o = context.active_object
        return o is not None and o.type == "MESH" and o.name in _results

    def execute(self, context):
        o = context.active_object
        n = core.select(o, _results[o.name], self.kind)
        self.report({"INFO"}, f"selected {n}")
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
        layout.label(text=core.summary(r), icon="CHECKMARK" if r["ok"] else "ERROR")
        col = layout.column(align=True)
        for kind, label, count in core.rows(r):
            row = col.row(align=True)
            row.label(text=f"{label}: {count}", icon="CHECKMARK" if count == 0 else "X")
            if count:
                row.operator(MESHCHECK_OT_select.bl_idname, text="", icon="RESTRICT_SELECT_OFF").kind = kind


def menu(self, context):
    self.layout.operator(MESHCHECK_OT_check.bl_idname)


classes = (MESHCHECK_OT_check, MESHCHECK_OT_select, MESHCHECK_PT_panel)


def register():
    sys.modules[ALIAS] = sys.modules[__name__]
    for c in classes:
        bpy.utils.register_class(c)
    bpy.types.VIEW3D_MT_object.append(menu)


def unregister():
    bpy.types.VIEW3D_MT_object.remove(menu)
    for c in reversed(classes):
        bpy.utils.unregister_class(c)
    _results.clear()
    if sys.modules.get(ALIAS) is sys.modules[__name__]:
        del sys.modules[ALIAS]
