import Proofs.QuicTPReadX86BoundSites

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

private theorem signedWord (word : Val) : Value.sval .q word = word.toInt := by
  rw [BitVec.toInt_eq_msb_cond]
  simp only [Value.sval, Value.uval, Value.trunc_q]
  rfl

private theorem strideLow (word factor : Val) : (Value.imulPair .q word factor).1 = word * factor := by
  unfold Value.imulPair
  rw [signedWord, signedWord]
  let product := word.toInt * factor.toInt
  change BitVec.ofNat 64 ((product % 2 ^ 128).toNat % 2 ^ 64) = word * factor
  have nonnegative := Int.emod_nonneg product (by decide : (2 : Int) ^ 128 ≠ 0)
  have reduced := congrArg Int.toNat (Int.emod_emod_of_dvd product
    (by decide : (2 : Int) ^ 64 ∣ (2 : Int) ^ 128))
  rw [Int.toNat_emod (hx := nonnegative) (hy := (by decide : 0 ≤ (2 : Int) ^ 64))] at reduced
  change (product % 2 ^ 128).toNat % 2 ^ 64 = (product % 2 ^ 64).toNat at reduced
  rw [reduced]
  have word_eq : BitVec.ofNat 64 (product % 2 ^ 64).toNat = BitVec.ofInt 64 product := by
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_ofInt]
    exact Int.emod_lt_of_pos _ (by decide)
  rw [word_eq]
  rw [show product = word.toInt * factor.toInt by rfl, BitVec.ofInt_mul,
    BitVec.ofInt_toInt, BitVec.ofInt_toInt]

theorem below (x y : Address) (f : Flags) :
    Cc.b.eval (Flags.sub .q x y f) = decide (x.toNat < y.toNat) := by
  have carry := unsignedCarry x y f
  change (!Cc.b.eval (Flags.sub .q x y f)) = _ at carry
  cases eq : Cc.b.eval (Flags.sub .q x y f) <;> rw [eq] at carry <;> simp_all <;> omega

def skipUniLog (b : Buffers) : List Event :=
  [⟨b.entry+787,5,[]⟩]

theorem skipUniScope (e : Loaded l a) : Scoped os.profile a.b (skipUniLog a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 787)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

def scaleDelayLog (b : Buffers) : List Event :=
  [⟨b.entry+836,7,[]⟩]

theorem scaleDelayScope (e : Loaded l a) : Scoped os.profile a.b (scaleDelayLog a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 836)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

theorem skipUni (e : Loaded l a) (c : Children Cpu)
    (h : LoopAt a s 787 cur wire q) (next : wordAt (bytes s.mem) (cell os.profile a.b 24) = last) :
    ∃ t, Route engine os.profile a.b c ((skipUniLog a.b).map Observation.step) s t ∧
      LoopAt a t 1308 cur wire q ∧ wordAt (bytes t.mem) (cell os.profile a.b 24) = last := by
  have step := boundOpStep14 e h.frame h.live h.pc
  have path : Path engine os.profile a.b (skipUniLog a.b) s (boundOp14 s) := by
    simpa [observe,h.pc,skipUniLog] using step
  have target : s.rip + 5 + 516 = a.b.entry + 1308 := by
    rw [h.pc];simp only [BitVec.add_assoc];rfl
  have canon : canonical (a.b.entry+1308) = true :=
    (e.executable _ (e.geometry.site (d := 1308) (by rw [size os];decide))).2
  rw [boundOp14,target,Cpu.setRipChecked,if_pos canon] at path
  exact ⟨_,.block path (skipUniScope e),⟨h.frame.sameMem rfl,h.live,rfl,h.sp,h.conn,h.cursor,h.stop,
    h.stage,h.df,h.ambient,h.mem⟩,next⟩

theorem scaleDelay (e : Loaded l a) (c : Children Cpu)
    (h : LoopAt a s 836 cur wire q) (next : wordAt (bytes s.mem) (cell os.profile a.b 24) = last) (val : s.regs.rdx = (BitVec.ofNat 64 n.val)) :
    ∃ t, Route engine os.profile a.b c ((scaleDelayLog a.b).map Observation.step) s t ∧
      LoopAt a t 843 cur wire q ∧ wordAt (bytes t.mem) (cell os.profile a.b 24) = last ∧
      t.regs.rdx = (BitVec.ofNat 64 (n.val * 1000)) := by
  have step := boundOpStep15 e h.frame h.live h.pc
  have path : Path engine os.profile a.b (scaleDelayLog a.b) s (boundOp15 s) := by
    simpa [observe,h.pc,scaleDelayLog] using step
  have pc : (boundOp15 s).rip = a.b.entry+843 := by
    change s.rip+7 = _
    rw [h.pc,BitVec.add_assoc];rfl
  refine ⟨_,.block path (scaleDelayScope e),
    ⟨h.frame.sameMem rfl,h.live,pc,h.sp,h.conn,h.cursor,h.stop,h.stage,h.df,h.ambient,h.mem⟩,next,?_⟩
  change (Value.imulPair .q s.regs.rdx 1000).1 = _
  rw [strideLow,val,BitVec.ofNat_mul];rfl

end Quic.TPRead.X86_64
