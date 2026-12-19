import Proofs.QuicTPReadRebind

namespace Quic.TPRead.Registered
open Quic.Baseline
open Quic.Put24.Contract (Profile)
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (inside)
open Quic.StreamFree.Registered (subvalid)
open EthLib.Networking.Quic (Varint)

def tokenState (q : Pending) (v : Wire) : Pending :=
  {q with seen := 2 :: q.seen, token := some v}

def tokenValue (p : Profile) (b : Buffers) (m : Bytes) :=
  octets m ((b.stage p).toNat + 72) 16

def tokenBase (p : Profile) (b : Buffers) := cell p b (stageOffset p + 72)

theorem tokenDecision (c : Context) (q : Pending) (v : Wire) (fresh : 2 ∉ q.seen) :
    accept c q 2 v =
      if c.server = false ∧ v.length = 16 then some (tokenState q v) else none := by
  cases role : c.server <;> by_cases sz : v.length = 16 <;>
    simp [accept,tokenState,guard,fresh,role,sz]

theorem tokenLength (n : Varint) :
    BitVec.ofNat 64 n.val ≠ 16 ↔ n.val ≠ 16 := by
  rw [ne_eq,← BitVec.toNat_inj,number_nat]
  rfl

variable {p : Profile} {b : Buffers} {m s t : Bytes} {cur : Address} {wire v : Wire}
    {q : Pending} {slots : List (Nat × Address)}

theorem tokenTracked (h : Tracked q) (fresh : 2 ∉ q.seen) (size : v.length = 16) :
    Tracked (tokenState q v) := by
  refine ⟨⟨h.staged.words,by simp [tokenState,size]⟩,
    List.nodup_cons.mpr ⟨fresh,h.unique⟩,?_,by simp [tokenState]⟩
  intro i hi
  rcases List.mem_cons.mp hi with rfl|old
  · decide
  · exact h.known _ old

/-- At the role and length guards the mask already includes ID 2.
    Capture the existing stack contents until the token copy succeeds. -/
theorem LoopMemory.tokenSnapshot (h : LoopMemory p b m s cur wire q slots)
    (fresh : 2 ∉ q.seen) :
    LoopMemory p b m s cur wire (tokenState q (tokenValue p b s)) slots := by
  refine ⟨tokenTracked h.tracked fresh (by simp [tokenValue,octets]),h.words,?_,h.unread⟩
  intro bs eq
  exact Option.some.inj eq

theorem Geometry.tokenWritable (g : Geometry p b) :
    inside (b.scratch p) (tokenBase p b) 16 :=
  g.frameWord (off := stageOffset p + 72) (by cases p <;> decide) (by decide)

theorem Geometry.tokenPos (g : Geometry p b) :
    (tokenBase p b).toNat = (b.stage p).toNat + 72 := by
  rw [tokenBase,g.cellPos (by cases p <;> decide),g.stage_nat,Nat.add_assoc]

theorem Geometry.tokenAlign (g : Geometry p b) :
    (tokenBase p b).toNat % 8 = 0 :=
  g.cellAligned (d := stageOffset p + 72) (by cases p <;> decide) (by cases p <;> decide)

end Quic.TPRead.Registered
