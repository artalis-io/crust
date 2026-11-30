--------------------------- MODULE Retirement ---------------------------
CONSTANT EarlyReclaim
VARIABLES phase, external
vars == <<phase, external>>
Init == /\ phase = "ready" /\ external = FALSE
Submit == /\ phase = "ready" /\ phase' = "submitted" /\ external' = TRUE
Cancel == /\ phase = "submitted" /\ phase' = "cancelling" /\ UNCHANGED external
Complete == /\ phase \in {"submitted", "cancelling"}
            /\ phase' = "completed" /\ UNCHANGED external
Retire == /\ external /\ external' = FALSE /\ UNCHANGED phase
Reclaim == /\ phase = "completed" /\ (EarlyReclaim \/ ~external)
           /\ phase' = "freed" /\ UNCHANGED external
Next == Submit \/ Cancel \/ Complete \/ Retire \/ Reclaim
Spec == Init /\ [][Next]_vars
Safe == phase = "freed" => ~external
NeverFreed == phase # "freed"
=============================================================================
