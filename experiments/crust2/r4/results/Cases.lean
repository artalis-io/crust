import Flow
namespace Crust2.Flow
set_option maxHeartbeats 16000000
set_option maxRecDepth 32000
def p7 : List Inst := [⟨0,.nop⟩,⟨1,.nop⟩,⟨2,.nop⟩,⟨7,.ref 1⟩,⟨6,.read⟩,⟨5,.nop⟩,⟨4,.bind 4⟩,⟨3,.nop⟩,⟨13,.ref 4⟩,⟨12,.read⟩,⟨11,.project 48 8⟩,⟨10,.read⟩,⟨9,.bind 9⟩,⟨8,.nop⟩,⟨16,.val (.provider 9591)⟩,⟨15,.nop⟩,⟨18,.ref 9⟩,⟨17,.read⟩,⟨21,.ref 4⟩,⟨20,.read⟩,⟨19,.nop⟩,⟨22,.val (.bytes 41304)⟩,⟨14,.dropBytes 9591⟩,⟨0,.exit false⟩]
def s7_0 : State := {band := ⟨0,0⟩, locals := [(1,.root 0)], extent := 41304, gen := 0, fields := [(48,8,.instanceRef)]}
def q7_0 : List Outcome := [⟨[2],.void,0,[]⟩]
theorem check7_0 : accepts p7 s7_0 q7_0 = true := by decide +kernel
def sound7_0 := allReturns check7_0

