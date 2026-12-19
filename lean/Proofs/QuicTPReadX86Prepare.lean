import Proofs.QuicTPReadX86PrepareSites

namespace Quic.TPRead.X86_64
open X86
open Quic.Baseline Quic.TPRead.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc (Bytes)

set_option maxRecDepth 50000
set_option maxHeartbeats 5000000

variable {os : OS} {l : Load os.profile} {a : Invocation os}

open Quic.HeapFree.Registered (inside)
open Quic.StreamFree.Registered (wordAt subvalid)
open Quic.TPWrite.X86_64 (read_word)
variable {s : Cpu}

open Quic.Vget (relativeAddress)
open Quic.TPWrite.X86_64 (byteRead)
variable {t : Cpu}
variable {m : Bytes} {cur last : Address} {wire : Wire} {i : Nat}


open EthLib.Networking.Quic (Varint)
variable {q : Pending} {id n : Varint} {key : Nat} {v xs : Wire}

variable {k : Identity}

def passSite (k : Identity) := cidByteOffset k + 16

def prepLog (k : Identity) (b : Buffers) : List Event :=
  [⟨b.entry + BitVec.ofNat 64 (prepareSite k + 0),5,[]⟩,
   ⟨b.entry + BitVec.ofNat 64 (prepareSite k + 5),3,[]⟩,
   ⟨b.entry + BitVec.ofNat 64 (prepareSite k + 8),3,[]⟩,
   ⟨b.entry + BitVec.ofNat 64 (prepareSite k + 11),2,[]⟩]

theorem prepScope (k : Identity) (e : Loaded l a) : Scoped os.profile a.b (prepLog k a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := prepareSite k + 0)
    (by rw [size os];cases k <;> decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := prepareSite k + 5)
    (by rw [size os];cases k <;> decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := prepareSite k + 8)
    (by rw [size os];cases k <;> decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := prepareSite k + 11)
    (by rw [size os];cases k <;> decide) (by decide) noAccess) ?_
  exact Scoped.empty

def prepareLog (k : Identity) (b : Buffers) (_n : Nat) :=
  prepLog k b

theorem prepareCID (e : Loaded l a) (c : Children Cpu)
    (h : LoopAt a s (prepareSite k) cur wire q) (small : v.length ≤ 20)
    (len : s.regs.r8 = BitVec.ofNat 64 v.length)
    (finish : wordAt (bytes s.mem) (cell os.profile a.b 24) = last)
    (stored : wordAt (bytes s.mem) (cell os.profile a.b 16) = BitVec.ofNat 64 v.length) :
    ∃ t, Route engine os.profile a.b c ((prepareLog k a.b v.length).map Observation.step) s t ∧
      LoopAt a t (if v.length = 0 then passSite k else cidByteOffset k) cur wire q ∧
      t.regs.r8 = BitVec.ofNat 64 v.length ∧
      wordAt (bytes t.mem) (cell os.profile a.b 24) = last ∧
      wordAt (bytes t.mem) (cell os.profile a.b 16) = BitVec.ofNat 64 v.length ∧
      t.regs.rdi = a.b.slot os.profile ∧ t.regs.r9 = 0 := by
  have zero : BitVec.ofNat 64 v.length = 0 ↔ v.length = 0 := by
    rw [← BitVec.toNat_inj,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
    rfl
  have p0 := h.pc
  have r0 := prepOpStep0 k (s := s) e h.frame h.live p0
  let u := prepOp0 s
  have p1 : u.rip = a.b.entry + BitVec.ofNat 64 (prepareSite k + 5) := by
    change s.rip + 5 = _
    rw [p0];simp only [BitVec.ofNat_add,BitVec.add_assoc];rfl
  have r1 := prepOpStep1 k (s := u) e (h.frame.sameMem rfl) h.live p1
  let w := prepOp1 u
  have p2 : w.rip = a.b.entry + BitVec.ofNat 64 (prepareSite k + 8) := by
    change u.rip + 3 = _
    rw [p1];simp only [BitVec.ofNat_add,BitVec.add_assoc];rfl
  have r2 := prepOpStep2 k (s := w) e (h.frame.sameMem rfl) h.live p2
  let y := prepOp2 w
  have p3 : y.rip = a.b.entry + BitVec.ofNat 64 (prepareSite k + 11) := by
    change w.rip + 3 = _
    rw [p2];simp only [BitVec.ofNat_add,BitVec.add_assoc];rfl
  have r3 := prepOpStep3 k (s := y) e (h.frame.sameMem rfl) h.live p3
  have path : Path engine os.profile a.b (prepLog k a.b) s (prepOp3 y) := by
    have steps := ((r0.append r1).append r2).append r3
    simpa [observe,prepLog,p0,p1,p2,p3] using steps
  have run := Route.block (c := c) path (prepScope k e)
  have slot : s.regs.rsp + 32 = a.b.slot os.profile := by rw [h.sp];cases os <;> rfl
  unfold prepOp3 at run
  have flag : Cc.e.eval y.flags = decide (v.length = 0) := by
    change Cc.e.eval (Flags.logic .q s.regs.r8 w.undefBit.1 w.flags) = _
    rw [len]
    apply Bool.eq_iff_iff.mpr
    simp [Cc.eval,Flags.logic,Flags.fromResult,Value.isZero,Value.trunc_q]
    simpa using zero
  simp only [flag,decide_eq_true_eq] at run
  by_cases empty : v.length = 0
  · rw [if_pos empty] at run ⊢
    have dest : y.rip + 2 + 16 = a.b.entry + BitVec.ofNat 64 (passSite k) := by
      rw [p3];cases k <;> simp only [BitVec.add_assoc] <;> rfl
    have canon : canonical (a.b.entry + BitVec.ofNat 64 (passSite k)) = true :=
      (e.executable _ (e.geometry.site (d := passSite k) (by rw [size os];cases k <;> decide))).2
    rw [dest,Cpu.setRipChecked,if_pos canon] at run
    exact ⟨_,run,⟨h.frame.sameMem rfl,h.live,rfl,h.sp,h.conn,h.cursor,h.stop,
      h.stage,h.df,h.ambient,h.mem⟩,len,finish,stored,slot,rfl⟩
  · rw [if_neg empty] at run ⊢
    have dest : y.rip + 2 = a.b.entry + BitVec.ofNat 64 (cidByteOffset k) := by
      rw [p3];cases k <;> simp only [BitVec.add_assoc] <;> rfl
    rw [dest] at run
    exact ⟨_,run,⟨h.frame.sameMem rfl,h.live,rfl,h.sp,h.conn,h.cursor,h.stop,
      h.stage,h.df,h.ambient,h.mem⟩,len,finish,stored,slot,rfl⟩

end Quic.TPRead.X86_64
