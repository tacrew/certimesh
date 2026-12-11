/* meshcheck C API. Link with -lmeshcheck (libmeshcheck.so / .a from rust/capi).
 *
 * A report is created by one of the mc_check_* functions and must be freed with
 * mc_report_free. Strings returned by accessors belong to the report.
 * Vertex and face numbers in reports are 1-based, as in OBJ files.
 */
#ifndef MESHCHECK_H
#define MESHCHECK_H

#include <stddef.h>
#include <stdint.h>

#ifdef __cplusplus
extern "C" {
#endif

typedef struct mc_report mc_report;

/* Check an OBJ file (path in UTF-8). */
mc_report *mc_check_obj_file(const char *path);

/* Check an STL file, binary or ASCII (path in UTF-8). */
mc_report *mc_check_stl_file(const char *path);

/* Check a PLY file, ASCII or binary (path in UTF-8). */
mc_report *mc_check_ply_file(const char *path);

/* Check OBJ text of `len` bytes (UTF-8, need not be NUL-terminated). */
mc_report *mc_check_obj_text(const char *text, size_t len);

/* Check a mesh given as arrays: `xyz` has 3 * nverts finite doubles, `faces` has 3 * nfaces
 * vertex numbers. `index_base` is 0 or 1: the number of the first vertex in `faces`.
 * A non-finite coordinate makes the report an error. */
mc_report *mc_check_mesh(const double *xyz, size_t nverts, const uint64_t *faces, size_t nfaces,
                         int index_base);

/* 1 = OK, 0 = NG, -1 = the input could not be read (see mc_report_error). */
int mc_report_ok(const mc_report *r);

/* Verdict of check 1..8 (1 = OK, 0 = NG), -1 on error or a bad number. */
int mc_report_check(const mc_report *r, int check);

/* The error message, or NULL if the input was read. */
const char *mc_report_error(const mc_report *r);

/* The report as JSON, in the format of `meshcheck --json`. */
const char *mc_report_json(const mc_report *r);

void mc_report_free(mc_report *r);

#ifdef __cplusplus
}
#endif

#endif
