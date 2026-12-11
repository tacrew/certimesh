// SPDX-License-Identifier: GPL-3.0-or-later
/* Smoke test of the C API: cc smoke.c -I../include -L../../target/release -lcertimesh */
#include <stdio.h>
#include <string.h>
#include "certimesh.h"

static int fails = 0;
#define EXPECT(c) do { if (!(c)) { printf("FAIL line %d: %s\n", __LINE__, #c); fails++; } } while (0)

int main(void) {
    /* tetrahedron, 0-based */
    double xyz[] = {0,0,0, 1,0,0, 0,1,0, 0,0,1};
    uint64_t tet[] = {0,2,1, 0,1,3, 1,2,3, 2,0,3};
    certimesh_report *r = certimesh_check_mesh(xyz, 4, tet, 4, 0);
    EXPECT(certimesh_report_ok(r) == 1);
    EXPECT(certimesh_report_error(r) == NULL);
    for (int i = 1; i <= 8; i++) EXPECT(certimesh_report_check(r, i) == 1);
    EXPECT(certimesh_report_check(r, 9) == -1);
    certimesh_report_free(r);

    /* one face missing: NG, check 3 fails */
    r = certimesh_check_mesh(xyz, 4, tet, 3, 0);
    EXPECT(certimesh_report_ok(r) == 0);
    EXPECT(certimesh_report_check(r, 3) == 0);
    EXPECT(strstr(certimesh_report_json(r), "\"boundary\"") != NULL);
    certimesh_report_free(r);

    /* OBJ text with a quad: input error */
    const char *quad = "v 0 0 0\nv 1 0 0\nv 1 1 0\nv 0 1 0\nf 1 2 3 4\n";
    r = certimesh_check_obj_text(quad, strlen(quad));
    EXPECT(certimesh_report_ok(r) == -1);
    EXPECT(certimesh_report_error(r) != NULL && strstr(certimesh_report_error(r), "line 5") != NULL);
    certimesh_report_free(r);

    /* the near-degenerate case where floating point says "degenerate" */
    r = certimesh_check_obj_file("../../../tests/near_degenerate_float_zero.obj");
    EXPECT(certimesh_report_ok(r) == 1);
    certimesh_report_free(r);
    r = certimesh_check_ply_file("../../../tests/ply_cube_be_float.ply");
    EXPECT(certimesh_report_ok(r) == 1);
    certimesh_report_free(r);
    r = certimesh_check_ply_file("../../../tests/ply_quad.ply");
    EXPECT(certimesh_report_ok(r) == -1);
    EXPECT(certimesh_report_error(r) != NULL && strstr(certimesh_report_error(r), "only triangles") != NULL);
    certimesh_report_free(r);
    printf("%s\n", fails ? "C API smoke test FAILED" : "C API smoke test ok");
    return fails != 0;
}
