import Proofs.QuicTPReadRISCV64StageWindow
import Proofs.QuicTPReadRISCV64Entry

noncomputable section
namespace Quic.TPRead.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.TPRead.Registered
open Quic.StreamFree.Registered (wordAt written submem subvalid)
open Quic.HeapAlloc.Registered (offset_nat)

set_option maxRecDepth 50000
set_option maxHeartbeats 7000000

variable {l : Load .linuxRV} {a : Invocation} {s : RAMMachine}

open Quic.Vget (relativeAddress)
open Quic.Put24.Contract (Profile)
variable {t : RAMMachine}
variable {m : Bytes} {cur last : Address} {wire : Wire} {i : Nat}

def passLog (k : ReadKind) (b : Buffers) : List Event :=
  [⟨address b.entry (readOffset k + 46),fetchWidth (address b.entry (readOffset k + 46)) (readOffset k + 46),[]⟩,
   ⟨address b.entry (readOffset k + 48),fetchWidth (address b.entry (readOffset k + 48)) (readOffset k + 48),[]⟩,
   ⟨address b.entry (readOffset k + 52),fetchWidth (address b.entry (readOffset k + 52)) (readOffset k + 52),[]⟩]

theorem passScope (k : ReadKind) (e : Loaded l a) :
    Scoped .linuxRV a.b (passLog k a.b) := by
  have g := e.geometry
  have top : readOffset k ≤ 316 := by cases k <;> decide
  have fw (j : Nat) : 0 < fetchWidth (address a.b.entry j) j ∧ fetchWidth (address a.b.entry j) j ≤ 4 := by
    unfold fetchWidth
    split <;> decide
  refine Scoped.cons (g.observed (d := (readOffset k + 46))
    (by change readOffset k + 46 + _ ≤ 1088;have := (fw (readOffset k + 46)).2;omega) (fw (readOffset k + 46)).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := (readOffset k + 48))
    (by change readOffset k + 48 + _ ≤ 1088;have := (fw (readOffset k + 48)).2;omega) (fw (readOffset k + 48)).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := (readOffset k + 52))
    (by change readOffset k + 52 + _ ≤ 1088;have := (fw (readOffset k + 52)).2;omega) (fw (readOffset k + 52)).1 noAccess) ?_
  exact Scoped.empty

variable {origin : RAMMachine} {k : ReadKind}

def callOffset (k : ReadKind) := readOffset k + 56

structure Caller (l : Load .linuxRV) (a : Invocation) (k : ReadKind) (origin t : RAMMachine)
    (cur last : Address) (wire : Wire) : Prop where
  pc : At (a := a) l t (callOffset k)
  sp : HasWord t 2 (a.b.fp .linuxRV)
  input : HasWord t 10 (a.b.slot .linuxRV)
  capacity : HasWord t 11 (arg .linuxRV a.b 8)
  output : HasWord t 12 (arg .linuxRV a.b 16)
  size : mappedBytes (mapping a t) (arg .linuxRV a.b 8) 8 = count wire
  kept : Retained origin t
  args : Arguments .linuxRV a.b (bytes a origin) (bytes a t) cur last wire
  data : Stores (fun v => mappedBytes (mapping a t) v 1) (a.b.slot .linuxRV) (window wire)

theorem Retained.move {base value : Address} {off dst : Nat} (h : Retained origin s)
    (vol : xreg dst ∈ [Register.x10,.x11,.x12]) : Retained origin (regStep base off s dst value) := by
  intro j hj
  have pc : j ≠ .PC := by rintro rfl; simp at hj
  have nx : j ≠ .nextPC := by rintro rfl; simp at hj
  have ne : j ≠ xreg dst := by
    rintro rfl
    simp at vol
    rcases vol with e|e|e <;> simp [e] at hj
  unfold regStep stage
  rw [read_put_other _ _ _ _ pc,read_put_other _ _ _ _ ne,read_put_other _ _ _ _ nx]
  exact h j hj

theorem pass (e : Loaded l a) (c : Children RAMMachine)
    (h : WindowAt l a k origin s cur last wire) :
    ∃ t, Route engine .linuxRV a.b c ((passLog k a.b).map Observation.step) s t ∧
      Caller l a k origin t cur last wire := by
  obtain ⟨r9,p10⟩ := one_add e h.pc (lhs := 0) (rhs := 14) (dst := 10) (readSite9 k)
    (readDecode9 k s (e.controls _ h.pc.frame).2.1) (.inl rfl) (.inr (validReg _ (by decide)))
    (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) 0 _ rfl h.slot rfl
  rw [show (0 : Address) + a.b.slot .linuxRV = a.b.slot .linuxRV by simp] at r9 p10
  rw [readWidth9 k] at p10
  let u := regStep l.actualEntry (readOffset k+46) s 10 (a.b.slot .linuxRV)
  change At (a := a) l u (readOffset k+48) at p10
  have slot : HasWord u 14 (a.b.slot .linuxRV) := h.slot.regKeep (by decide)
  have src : HasWord u 10 (a.b.slot .linuxRV) := word_set (validReg _ (by decide)) _
  obtain ⟨r10,p11⟩ := one_addi e p10 (src := 14) (dst := 11) (readSite10 k)
    (readDecode10 k u (e.controls _ p10.frame).2.2) (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ slot 8 rfl
  rw [show a.b.slot .linuxRV + sign_extend (m := 64) (8 : BitVec 12) = arg .linuxRV a.b 8 from rfl] at r10 p11
  rw [readWidth10 k] at p11
  let v := regStep l.actualEntry (readOffset k+48) u 11 (arg .linuxRV a.b 8)
  change At (a := a) l v (readOffset k+52) at p11
  have cap : HasWord v 11 (arg .linuxRV a.b 8) := word_set (validReg _ (by decide)) _
  obtain ⟨r11,p12⟩ := one_addi e p11 (src := 14) (dst := 12) (readSite11 k)
    (readDecode11 k v (e.controls _ p11.frame).2.2) (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ (slot.regKeep (by decide)) 16 rfl
  rw [show a.b.slot .linuxRV + sign_extend (m := 64) (16 : BitVec 12) = arg .linuxRV a.b 16 from rfl] at r11 p12
  rw [readWidth11 k] at p12
  let w := regStep l.actualEntry (readOffset k+52) v 12 (arg .linuxRV a.b 16)
  change At (a := a) l w (callOffset k) at p12
  have log : [observe (address l.actualEntry (readOffset k+46)) (readOffset k+46) s,
      observe (address l.actualEntry (readOffset k+48)) (readOffset k+48) u,
      observe (address l.actualEntry (readOffset k+52)) (readOffset k+52) v] = passLog k a.b := by
    rw [← e.located.entry]
    cases k <;> rfl
  have path : Path engine .linuxRV a.b (passLog k a.b) s w := by
    rw [← log];exact r9.path.append (r10.path.append r11.path)
  have keepU : Retained s u := Retained.move (fun _ _ => rfl) (by simp [xreg])
  have keepV : Retained s v := keepU.move (by simp [xreg])
  have keepW : Retained s w := keepV.move (by simp [xreg])
  have same : bytes a w = bytes a s := by
    rw [show bytes a w = bytes a v from bytesReg,show bytes a v = bytes a u from bytesReg,bytesReg]
  refine ⟨w,.block path (passScope k e),p12,keepW.word (by decide) h.sp,
    (src.regKeep (by decide)).regKeep (by decide),cap.regKeep (by decide),
    word_set (validReg _ (by decide)) _,?_,fun j hj => (keepW j hj).trans (h.kept j hj),?_,?_⟩
  · exact (mappedWord (e.geometry.argFit (by decide)) same).trans h.args.size
  · rw [same];exact h.args
  · intro i hi
    have data := h.data i hi
    dsimp only at data ⊢
    rw [readByte,same,← readByte];exact data

end Quic.TPRead.RISCV64
