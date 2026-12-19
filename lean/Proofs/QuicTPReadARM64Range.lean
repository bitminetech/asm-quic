import Proofs.QuicTPReadARM64ReadSites

namespace Quic.TPRead.ARM64
open Quic.Baseline Quic.TPRead.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc (Bytes)

set_option maxRecDepth 50000
set_option maxHeartbeats 5000000

variable {os : OS} {l : Load os.profile} {a : Invocation os}

open Quic.HeapFree.Registered (inside)
open Quic.StreamFree.Registered (wordAt subvalid)
open Quic.TPWrite.ARM64 (read_word)
variable {s : Arm64.State}

open Quic.Vget (relativeAddress)
open Arm64
variable {t : Arm64.State}
variable {m : Bytes} {cur last : Address} {wire : Wire} {i : Nat}

def testLog (k : ReadKind) (b : Buffers) : List Event :=
  [⟨b.entry + BitVec.ofNat 64 (readOffset k),4,[]⟩,
   ⟨b.entry + BitVec.ofNat 64 (readOffset k + 4),4,[]⟩]

theorem testRange (k : ReadKind) (e : Loaded l a) (c : Children Arm64.State)
    (seg : Segment a.b (bytes s.mem) cur last wire)
    (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + BitVec.ofNat 64 (readOffset k))
    (src : reg s 0 = cur) (bound : reg s 1 = last) :
    Route engine os.profile a.b c ((testLog k a.b).map Observation.step) s
      {read0 s with pc := a.b.entry + BitVec.ofNat 64 (readOffset k + if wire.length = 0 then 96 else 8)} := by
  let u := read0 s
  have p : u.pc = a.b.entry + BitVec.ofNat 64 (readOffset k + 4) := by
    change s.pc + 4 = _
    rw [pc,BitVec.add_assoc,BitVec.ofNat_add];rfl
  have path : Path engine os.profile a.b (testLog k a.b) s (read1 u) := by
    have r := (readPath0 k e f live pc).append (readPath1 k (s := u) e f live p)
    cases k <;> exact r
  have scope : Scoped os.profile a.b (testLog k a.b) :=
    .cons (e.geometry.observed (d := readOffset k) (by rw [size os]; cases k <;> decide) (by decide) noAccess)
      (.cons (e.geometry.observed (d := readOffset k + 4) (by rw [size os]; cases k <;> decide) (by decide) noAccess) .empty)
  have cond : ConditionHolds .CS u.pstate = decide (last.toNat ≤ cur.toNat) := by
    change ConditionHolds .CS (AddWithCarry64 (reg s 0) (~~~reg s 1) true).2 = _
    rw [unsignedCarry,src,bound]
  have jump : u.pc + 92 = a.b.entry + BitVec.ofNat 64 (readOffset k + 96) := by
    rw [p]; simp only [BitVec.ofNat_add,BitVec.add_assoc];rfl
  have fall : u.pc + 4 = a.b.entry + BitVec.ofNat 64 (readOffset k + 8) := by
    rw [p]; simp only [BitVec.ofNat_add,BitVec.add_assoc];rfl
  have r := Route.block (c := c) path scope
  have hi := seg.size
  unfold read1 at r
  rw [cond] at r
  by_cases done : wire.length = 0
  · simp only [done,if_true,show last.toNat ≤ cur.toNat by omega,decide_true] at r ⊢
    rw [jump] at r
    exact r
  · simp only [done,if_false,show ¬last.toNat ≤ cur.toNat by omega,decide_false,Bool.false_eq_true,fall] at r ⊢
    exact r

end Quic.TPRead.ARM64
