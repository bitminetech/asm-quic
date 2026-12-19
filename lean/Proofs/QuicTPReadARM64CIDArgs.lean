import Proofs.QuicTPReadARM64CIDArgSites
import Proofs.QuicTPReadCIDSpill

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


open EthLib.Networking.Quic (Varint)
variable {q : Pending} {id n : Varint} {key : Nat} {v xs : Wire}

variable {k : Identity}

structure CIDArgs (a : Invocation os) (s : Arm64.State) (k : Identity)
    (cur last : Address) (wire v : Wire) (q : Pending) : Prop where
  loop : LoopAt a s (cidOffset k) cur wire q
  ptr : reg s 0 = (a.b.slot os.profile)
  sizePtr : reg s 1 = (cell os.profile a.b (countOffset os.profile))
  record : reg s 2 = (Quic.Equal.address a.b.connection k.offset)
  output : reg s 3 = (cell os.profile a.b (resultOffset os.profile))
  finish : reg s 26 = last
  count : wordAt (bytes s.mem) (cell os.profile a.b (countOffset os.profile)) = BitVec.ofNat 64 v.length
  data : Stores s.mem.read8 (a.b.slot os.profile) v

def cidArgsLog (k : Identity) (p : Profile) (b : Buffers) : List Event :=
  [⟨b.entry + BitVec.ofNat 64 (passSite k + 0),4,[]⟩,
   ⟨b.entry + BitVec.ofNat 64 (passSite k + 4),4,[(.write,cell p b 144,8)]⟩,
   ⟨b.entry + BitVec.ofNat 64 (passSite k + 8),4,[]⟩,
   ⟨b.entry + BitVec.ofNat 64 (passSite k + 12),4,[]⟩,
   ⟨b.entry + BitVec.ofNat 64 (passSite k + 16),4,[]⟩]

theorem cidArgsScope (k : Identity) (e : Loaded l a) : Scoped os.profile a.b (cidArgsLog k os.profile a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := passSite k + 0)
    (by rw [size os];cases k <;> decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := passSite k + 4)
    (by rw [size os];cases k <;> decide) (by decide) (singleAccess
      (x := (.write,cell os.profile a.b 144,8))
      (show writes os.profile a.b (cell os.profile a.b 144) 8 from
        .inr (g.frameWord (off := 144) (by cases os <;> decide) (by decide))))) ?_
  refine Scoped.cons (g.observed (d := passSite k + 8)
    (by rw [size os];cases k <;> decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := passSite k + 12)
    (by rw [size os];cases k <;> decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := passSite k + 16)
    (by rw [size os];cases k <;> decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem passCID (e : Loaded l a) (c : Children Arm64.State)
    (input : CIDInput a s k cur last wire v q) (small : v.length ≤ 20) :
    ∃ t, Route engine os.profile a.b c ((cidArgsLog k os.profile a.b).map Observation.step) s t ∧
      CIDArgs a t k cur last wire v q := by
  have h := input.atPass
  have g := e.geometry
  have p0 := h.pc
  have r0 := argOpStep0 k (s := s) e h.frame h.live p0
  let u := argOp0 s
  have p1 : u.pc = a.b.entry + BitVec.ofNat 64 (passSite k + 4) := by
    change s.pc + 4 = _
    rw [p0];simp only [BitVec.ofNat_add,BitVec.add_assoc];rfl
  have al : u.spAligned = true :=
    Quic.StreamAdvance.ARM64.spAligned_of_mod _ (by change s.sp.toNat % 16 = 0;rw [h.sp];exact g.fp_aligned)
  have addr : u.sp + 144 = cell os.profile a.b 144 := by change s.sp + 144 = _;rw [h.sp];rfl
  have ok : writes os.profile a.b (cell os.profile a.b 144) 8 :=
    .inr (g.frameWord (off := 144) (by cases os <;> decide) (by decide))
  have lo : u.mem.canWrite (u.sp+144) 8 = true := by
    rw [addr];exact Framed.write e h.frame _ _ ok
  have r1 := argOpStep1 k (s := u) e h.frame h.live p1 al lo
  let w := argOp1 u
  have p2 : w.pc = a.b.entry + BitVec.ofNat 64 (passSite k + 8) := by
    change u.pc + 4 = _
    rw [p1];simp only [BitVec.ofNat_add,BitVec.add_assoc];rfl
  have val : reg u 25 = BitVec.ofNat 64 v.length := input.count
  obtain ⟨frame,store⟩ := store_at (s := u) (t := w) (w := BitVec.ofNat 64 v.length) e h.frame ok
    (by rw [← addr,← val];rfl)
  obtain ⟨mem,count⟩ := h.mem.spill g (d := 144) (by cases os <;> decide) (by decide)
    (by intro i hi;simp [saved] at hi;omega) store
  have data : Stores w.mem.read8 (a.b.slot os.profile) v := by
    apply cidSpill g (d := 144) (by cases os <;> decide) (by cases os <;> decide) small input.data _ _ store
    · intro v
      exact (congrArg UInt8.toBitVec (Quic.StreamAdvance.ARM64.bytes_address _ v)).symm
    · intro v
      exact (congrArg UInt8.toBitVec (Quic.StreamAdvance.ARM64.bytes_address _ v)).symm
  have r2 := argOpStep2 k (s := w) e frame h.live p2
  let y := argOp2 w
  have p3 : y.pc = a.b.entry + BitVec.ofNat 64 (passSite k + 12) := by
    change w.pc + 4 = _
    rw [p2];simp only [BitVec.ofNat_add,BitVec.add_assoc];rfl
  have r3 := argOpStep3 k (s := y) e frame h.live p3
  let z := argOp3 k y
  have p4 : z.pc = a.b.entry + BitVec.ofNat 64 (passSite k + 16) := by
    change y.pc + 4 = _
    rw [p3];simp only [BitVec.ofNat_add,BitVec.add_assoc];rfl
  have r4 := argOpStep4 k (s := z) e frame h.live p4
  let t := argOp4 z
  have p5 : t.pc = a.b.entry + BitVec.ofNat 64 (passSite k + 20) := by
    change z.pc + 4 = _
    rw [p4];simp only [BitVec.ofNat_add,BitVec.add_assoc];rfl
  have path : Path engine os.profile a.b (cidArgsLog k os.profile a.b) s t := by
    have steps := (((r0.append r1).append r2).append r3).append r4
    have log : [observe a.b.entry (cidByteIndex k + 5 + 0) s,
        observe a.b.entry (cidByteIndex k + 5 + 1) u,
        observe a.b.entry (cidByteIndex k + 5 + 2) w,
        observe a.b.entry (cidByteIndex k + 5 + 3) y,
        observe a.b.entry (cidByteIndex k + 5 + 4) z] =
        cidArgsLog k os.profile a.b := by
      cases k <;> simp [observe,cidArgsLog,passSite,cidByteOffset,cidByteIndex,cell,show u.sp = a.b.fp os.profile from h.sp]
    rw [← log];exact steps
  rw [afterPass] at p5
  refine ⟨t,.block path (cidArgsScope k e),⟨frame,h.live,p5,h.sp,h.conn,h.cursor,h.stop,
    h.seen,h.ambient,mem⟩,input.slot,?_,?_,?_,input.finish,?_,data⟩
  · change s.sp + 144 = _
    rw [h.sp];cases os <;> rfl
  · change reg s 19 + BitVec.ofNat 64 k.offset = _
    rw [h.conn];rfl
  · change s.sp + 152 = _
    rw [h.sp];cases os <;> rfl
  · rw [show countOffset os.profile = 144 by cases os <;> rfl]
    exact count

end Quic.TPRead.ARM64
