import Proofs.QuicConnTellFields
import Proofs.QuicConnTellPublic

namespace Quic.ConnTell

inductive Ending where
  | skip
  | clear
  | emit (known : Bool)
  deriving DecidableEq, Repr

def connecting (q : Request) (c : Cursor) : Bool :=
  if c.flags &&& 2 = 0 then false
  else if c.flags &&& 1 ≠ 0 then false
  else if q.phase ≠ 2 then false else true

def walking (q : Request) (c : Cursor) : Bool :=
  if c.flags &&& 1 = 0 then false else if q.phase ≠ 2 then false else true

def ending (q : Request) (c : Cursor) : Ending :=
  if c.flags &&& 4 = 0 then .skip
  else if q.phase.toNat < 3 then .skip
  else if c.flags &&& 1 ≠ 0 then .emit true
  else if q.role ≠ 0 then .clear else .emit false

variable {q : Request} {c : Cursor}

theorem announcedWalk (go : connecting q c = true) : walking q (announce c) = true := by
  have bit : (announce c).flags &&& 1 = 1 := by
    change (((c.flags ||| 1) &&& ~~~2) &&& 1) = 1
    rw [BitVec.and_assoc,show (~~~(2 : Word)) &&& 1 = 1 from rfl]
    rw [BitVec.and_or_distrib_right,BitVec.and_self,BitVec.or_comm]
    apply BitVec.eq_of_getLsbD_eq
    intro i _
    simp only [BitVec.getLsbD_or,BitVec.getLsbD_and]
    cases (1 : Word).getLsbD i <;> simp
  unfold connecting at go
  unfold walking
  rw [bit,if_neg (by decide)]
  split at go
  · contradiction
  split at go
  · contradiction
  exact go

theorem afterWalking (go : walking q c = true) (d : Cursor) : ending q d = .skip := by
  have phase : q.phase = 2 := by
    by_cases ph : q.phase = 2
    · exact ph
    · unfold walking at go
      split at go
      · contradiction
      · contradiction
  unfold ending
  rw [if_pos (show q.phase.toNat < 3 by rw [phase];decide)]
  split <;> rfl

def selectPlan (q : Request) (c : Cursor) : Plan :=
  if connecting q c then if 216 ≤ room q c then .connect else .idle
  else if walking q c then .streams
  else match ending q c with
    | .skip => .idle
    | .clear => .silent
    | .emit k => if 48 ≤ room q c then .finish k else .idle

theorem dispatch (q : Request) (c : Cursor) : selectPlan q c = plan q c := by
  have lt : q.phase < 3 ↔ q.phase.toNat < 3 := Iff.rfl
  have be : (c.flags &&& 1 != 0) = decide (c.flags &&& 1 ≠ 0) := by
    apply Bool.eq_iff_iff.mpr
    rw [bne_iff_ne,decide_eq_true_eq]
  by_cases phase : q.phase = 2
  · have early : q.phase.toNat < 3 := by rw [phase];decide
    by_cases known : c.flags &&& 1 = 0 <;> by_cases want : c.flags &&& 2 = 0 <;>
      simp only [selectPlan,plan,connecting,walking,ending,ne_eq,known,want,lt,early,
        not_true_eq_false,not_false_eq_true,true_and,false_and,
        Bool.false_eq_true,↓reduceIte] <;> simp [phase]
  · by_cases known : c.flags &&& 1 = 0 <;> by_cases gone : c.flags &&& 4 = 0 <;>
      by_cases early : q.phase.toNat < 3 <;> by_cases inbound : q.role = 0 <;>
      simp only [selectPlan,plan,connecting,walking,ending,be,ne_eq,phase,known,gone,lt,early,inbound,
        not_true_eq_false,not_false_eq_true,true_and,false_and,
        Bool.false_eq_true,↓reduceIte,decide_true,true_or,false_or] <;>
      simp

namespace Registered

open Quic.HeapAlloc (Bytes)
open Quic.StreamFree.Registered (wordAt)

structure GateData (b : Buffers) (m : Bytes) (q : Request) (c : Cursor) : Prop where
  flags : wordAt m (b.connection+72) = c.flags
  phase : wordAt m (b.connection+8) = q.phase
  role : wordAt m (b.connection+16) = q.role

theorem Installed.gates {p b m t slots} (bank : Installed p b m t slots)
    (g : Geometry p b) (req : readRequest b m = q) (cur : readCursor b m = c) :
    GateData b t q c := by
  subst q c
  exact ⟨bank.connField g (d := 72) (by decide),bank.connField g (d := 8) (by decide),
    bank.connField g (d := 16) (by decide)⟩

end Registered
end Quic.ConnTell
