import Flow
namespace Crust2.Flow
set_option maxHeartbeats 16000000
set_option maxRecDepth 32000
def p2 : List Inst := [⟨0,.nop⟩,⟨1,.nop⟩,⟨2,.nop⟩,⟨7,.ref 1⟩,⟨6,.read⟩,⟨5,.nop⟩,⟨4,.bind 4⟩,⟨3,.nop⟩,⟨13,.ref 4⟩,⟨12,.read⟩,⟨11,.project 56 8⟩,⟨10,.read⟩,⟨9,.bind 9⟩,⟨8,.nop⟩,⟨16,.val (.provider 9591)⟩,⟨15,.nop⟩,⟨18,.ref 9⟩,⟨17,.read⟩,⟨21,.ref 4⟩,⟨20,.read⟩,⟨19,.nop⟩,⟨22,.val (.bytes 319440)⟩,⟨14,.dropBytes 9591⟩,⟨0,.exit false⟩]
def s2_0 : State := {band := ⟨0,0⟩, locals := [(1,.root 0)], extent := 319440, gen := 0, fields := [(56,8,.instanceRef)]}
def q2_0 : List Outcome := [⟨[2],.void,0,[]⟩]
theorem check2_0 : accepts p2 s2_0 q2_0 = true := by decide +kernel
def sound2_0 := allReturns check2_0
def p3 : List Inst := [⟨0,.nop⟩,⟨1,.nop⟩,⟨2,.nop⟩,⟨3,.nop⟩,⟨7,.ref 2⟩,⟨6,.read⟩,⟨5,.invert⟩,⟨4,.test 5⟩,⟨12,.val (.num 0)⟩,⟨11,.nullCast⟩,⟨10,.nop⟩,⟨9,.nullCast⟩,⟨8,.exit true⟩,⟨16,.ref 1⟩,⟨15,.read⟩,⟨17,.val (.num 1)⟩,⟨14,.cmp true⟩,⟨13,.test 3⟩,⟨19,.ref 1⟩,⟨20,.val (.num 1)⟩,⟨18,.put⟩,⟨24,.ref 1⟩,⟨23,.read⟩,⟨25,.val (.num 9)⟩,⟨22,.cmp false⟩,⟨21,.test 3⟩,⟨27,.ref 1⟩,⟨28,.val (.num 9)⟩,⟨26,.put⟩,⟨34,.val (.provider 7802)⟩,⟨33,.nop⟩,⟨36,.ref 2⟩,⟨35,.read⟩,⟨37,.val (.bytes 16)⟩,⟨32,.obtainBytes 7802⟩,⟨31,.nop⟩,⟨30,.bind 30⟩,⟨29,.nop⟩,⟨45,.ref 30⟩,⟨44,.read⟩,⟨43,.invert⟩,⟨42,.test 5⟩,⟨50,.val (.num 0)⟩,⟨49,.nullCast⟩,⟨48,.nop⟩,⟨47,.nullCast⟩,⟨46,.exit true⟩,⟨54,.ref 30⟩,⟨53,.read⟩,⟨52,.project 0 4⟩,⟨56,.ref 1⟩,⟨55,.read⟩,⟨51,.put⟩,⟨60,.ref 30⟩,⟨59,.read⟩,⟨58,.project 8 8⟩,⟨62,.ref 2⟩,⟨61,.read⟩,⟨57,.put⟩,⟨66,.ref 30⟩,⟨65,.read⟩,⟨64,.nop⟩,⟨63,.exit true⟩]
def s3_0 : State := {band := ⟨(-2147483648),2147483647⟩, locals := [(1,.input),(2,.nil)], extent := 0, gen := 0, fields := []}
def q3_0 : List Outcome := [⟨[],.nil,0,[]⟩]
theorem check3_0 : accepts p3 s3_0 q3_0 = true := by decide +kernel
def sound3_0 := allReturns check3_0
def s3_1 : State := {band := ⟨(-2147483648),0⟩, locals := [(1,.input),(2,.instanceRef)], extent := 0, gen := 0, fields := []}
def q3_1 : List Outcome := [⟨[1],.root 0,16,[(8,8,.instanceRef),(0,4,.num 1)]⟩,⟨[0],.nil,0,[]⟩]
theorem check3_1 : accepts p3 s3_1 q3_1 = true := by decide +kernel
def sound3_1 := allReturns check3_1
def s3_2 : State := {band := ⟨1,9⟩, locals := [(1,.input),(2,.instanceRef)], extent := 0, gen := 0, fields := []}
def q3_2 : List Outcome := [⟨[1],.root 0,16,[(8,8,.instanceRef),(0,4,.input)]⟩,⟨[0],.nil,0,[]⟩]
theorem check3_2 : accepts p3 s3_2 q3_2 = true := by decide +kernel
def sound3_2 := allReturns check3_2
def s3_3 : State := {band := ⟨10,2147483647⟩, locals := [(1,.input),(2,.instanceRef)], extent := 0, gen := 0, fields := []}
def q3_3 : List Outcome := [⟨[1],.root 0,16,[(8,8,.instanceRef),(0,4,.num 9)]⟩,⟨[0],.nil,0,[]⟩]
theorem check3_3 : accepts p3 s3_3 q3_3 = true := by decide +kernel
def sound3_3 := allReturns check3_3
def p4 : List Inst := [⟨0,.nop⟩,⟨1,.nop⟩,⟨2,.nop⟩,⟨6,.ref 1⟩,⟨5,.read⟩,⟨4,.invert⟩,⟨3,.test 1⟩,⟨7,.exit false⟩,⟨12,.ref 1⟩,⟨11,.read⟩,⟨10,.nop⟩,⟨9,.bind 9⟩,⟨8,.nop⟩,⟨15,.val (.provider 9591)⟩,⟨14,.nop⟩,⟨19,.ref 9⟩,⟨18,.read⟩,⟨17,.project 8 8⟩,⟨16,.read⟩,⟨22,.ref 9⟩,⟨21,.read⟩,⟨20,.nop⟩,⟨23,.val (.bytes 16)⟩,⟨13,.dropBytes 9591⟩,⟨0,.exit false⟩]
def s4_0 : State := {band := ⟨0,0⟩, locals := [(1,.nil)], extent := 0, gen := 0, fields := []}
def q4_0 : List Outcome := [⟨[],.void,0,[]⟩]
theorem check4_0 : accepts p4 s4_0 q4_0 = true := by decide +kernel
def sound4_0 := allReturns check4_0
def s4_1 : State := {band := ⟨0,0⟩, locals := [(1,.root 0)], extent := 16, gen := 0, fields := [(8,8,.instanceRef)]}
def q4_1 : List Outcome := [⟨[2],.void,0,[]⟩]
theorem check4_1 : accepts p4 s4_1 q4_1 = true := by decide +kernel
def sound4_1 := allReturns check4_1

