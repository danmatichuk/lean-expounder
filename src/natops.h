/* The theorems ImplAux.NatOp.* on which the rule "nat" rests, for each operation: Isabelle proves the rule for an operation
   from them (natops in Semantic/sem_cert.ML). Used by tc.c, which computes with an operation only after them, and by scan.c */
#ifndef NATOPS_H
#define NATOPS_H
#include <stddef.h>
static const char *natop_add[] = {"add_zero", "add_succ", NULL};
static const char *natop_mul[] = {"add_zero", "add_succ", "mul_zero", "mul_succ", NULL};
static const char *natop_sub[] = {"pred_zero", "pred_succ", "sub_zero", "sub_succ", NULL};
static const char *natop_pow[] = {"add_zero", "add_succ", "mul_zero", "mul_succ", "pow_zero", "pow_succ", NULL};
static const char *natop_ble[] = {"ble_zz", "ble_zs", "ble_sz", "ble_ss", NULL};
static const char *natop_beq[] = {"beq_zz", "beq_zs", "beq_sz", "beq_ss", NULL};
/* div and mod by natop_divmod: with add, mul and ble */
static const char *natop_divmod[] = {"div_zero", "div_mod", "mod_lt", "add_zero", "add_succ", "mul_zero", "mul_succ",
                               "ble_zz", "ble_zs", "ble_sz", "ble_ss", NULL};
/* the bitwise operations by their halves (natop_land and the like): with add, mul, div, mod and beq,
   lor and xor with sub too; the shifts with mul, or div; gcd by Euclid's step, with mod */
static const char *natop_land[] = {"land_zl", "land_sz", "land_ss", "add_zero", "add_succ", "mul_zero", "mul_succ",
                             "div_zero", "div_mod", "mod_lt", "ble_zz", "ble_zs", "ble_sz", "ble_ss",
                             "beq_zz", "beq_zs", "beq_sz", "beq_ss", NULL};
static const char *natop_lor[] = {"lor_zl", "lor_sz", "lor_ss", "add_zero", "add_succ", "mul_zero", "mul_succ",
                            "pred_zero", "pred_succ", "sub_zero", "sub_succ",
                            "div_zero", "div_mod", "mod_lt", "ble_zz", "ble_zs", "ble_sz", "ble_ss",
                            "beq_zz", "beq_zs", "beq_sz", "beq_ss", NULL};
static const char *natop_xor[] = {"xor_zl", "xor_sz", "xor_ss", "add_zero", "add_succ", "mul_zero", "mul_succ",
                            "pred_zero", "pred_succ", "sub_zero", "sub_succ",
                            "div_zero", "div_mod", "mod_lt", "ble_zz", "ble_zs", "ble_sz", "ble_ss",
                            "beq_zz", "beq_zs", "beq_sz", "beq_ss", NULL};
static const char *natop_shl[] = {"shl_zero", "shl_succ", "add_zero", "add_succ", "mul_zero", "mul_succ", NULL};
static const char *natop_shr[] = {"shr_zero", "shr_succ", "div_zero", "div_mod", "mod_lt", "add_zero", "add_succ",
                            "mul_zero", "mul_succ", "ble_zz", "ble_zs", "ble_sz", "ble_ss", NULL};
static const char *natop_gcd[] = {"gcd_zero", "gcd_succ", "div_zero", "div_mod", "mod_lt", "add_zero", "add_succ",
                            "mul_zero", "mul_succ", "ble_zz", "ble_zs", "ble_sz", "ble_ss", NULL};
static const char *natop_pred[] = {"pred_zero", "pred_succ", NULL};
static const struct { const char *op, **thms; } natop_table[] = {
  {"Nat.add", natop_add}, {"Nat.mul", natop_mul}, {"Nat.pred", natop_pred}, {"Nat.sub", natop_sub}, {"Nat.pow", natop_pow}, {"ImplAux.NatOp.ble", natop_ble},
  {"ImplAux.NatOp.beq", natop_beq}, {"Nat.div", natop_divmod}, {"Nat.mod", natop_divmod}, {"Nat.land", natop_land}, {"Nat.lor", natop_lor}, {"Nat.xor", natop_xor},
  {"Nat.shiftLeft", natop_shl}, {"Nat.shiftRight", natop_shr}, {"Nat.gcd", natop_gcd}, {NULL, NULL}};
#endif
