import Reduce
namespace CRust.ResourceCFG.L1a
open GraphArithmetic L1
set_option maxHeartbeats 15000000
set_option maxRecDepth 8192
def r0 : Row := [1, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def r1 : Row := [-18446744073709551615, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0]
def r2 : Row := [18446744073709551615, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0]
def r3 : Row := [1, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0]
def r4 : Row := [0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def r5 : Row := [-18446744073709551615, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def r6 : Row := [0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def r7 : Row := [-18446744073709551615, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def r8 : Row := [0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def r9 : Row := [-18446744073709551615, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def r10 : Row := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0]
def r11 : Row := [-18446744073709551615, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0]
def r12 : Row := [0, 0, 0, 0, 0, 1, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def r13 : Row := [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0]
def r14 : Row := [0, 0, 0, 0, 0, -1, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0]
def r15 : Row := [0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0]
def r16 : Row := [1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0]
def r17 : Row := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0]
def r18 : Row := [-18446744073709551615, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0]
def r19 : Row := [0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0]
def r20 : Row := [9223372036854775808, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def r21 : Row := [-9223372036854775807, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def r22 : Row := [0, 0, 0, 0, 0, 0, -2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0]
def r23 : Row := [0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0]
def r24 : Row := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0]
def r25 : Row := [-18446744073709551615, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0]
def c0 : Context := [r0,r1,r2,r3,r4,r5,r6,r7,r8,r9,r10,r11,r12]
theorem path0 : context [0] = some c0 := by
  unfold context
  kernel_segment
def c1 : Context := [r0,r1,r2,r13,r4,r5,r6,r7,r8,r9,r10,r11,r12]
theorem path1 : context [1] = some c1 := by
  unfold context
  kernel_segment
def c2 : Context := [r0,r1,r2,r13,r14,r15,r16,r4,r5,r6,r7,r8,r9,r10,r11,r17,r18,r12]
theorem path2 : context [1, 0] = some c2 := by
  unfold context
  kernel_segment
def c3 : Context := [r0,r1,r2,r13,r14,r15,r19,r4,r5,r6,r7,r8,r9,r10,r11,r17,r18,r12]
theorem path3 : context [1, 1] = some c3 := by
  unfold context
  kernel_segment
def c4 : Context := [r0,r1,r2,r13,r14,r15,r16,r20,r4,r5,r6,r7,r8,r9,r10,r11,r17,r18,r12]
theorem path4 : context [1, 0, 0] = some c4 := by
  unfold context
  kernel_segment
def c5 : Context := [r0,r1,r2,r13,r14,r15,r16,r21,r4,r5,r6,r7,r8,r9,r10,r11,r17,r18,r12]
theorem path5 : context [1, 0, 1] = some c5 := by
  unfold context
  kernel_segment
def c6 : Context := [r0,r1,r2,r13,r14,r15,r16,r21,r22,r23,r4,r5,r6,r7,r8,r9,r10,r11,r17,r18,r24,r25,r12]
theorem path6 : context [1, 0, 1, 1] = some c6 := by
  unfold context
  kernel_segment
def c7 : Context := [r0,r1,r2,r13,r14,r15,r16,r21,r22,r23,r4,r5,r6,r7,r8,r9,r10,r11,r17,r18,r24,r25,r12]
theorem path7 : context [1, 0, 1, 0] = some c7 := by
  unfold context
  kernel_segment
def c8 : Context := [r0,r1,r2,r13,r14,r15,r16,r21,r22,r23,r4,r5,r6,r7,r8,r9,r10,r11,r17,r18,r24,r25,r12]
theorem path8 : context [1, 0, 1, 0, 0] = some c8 := by
  unfold context
  kernel_segment
