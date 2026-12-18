import Proofs.QuicCertExtsRISCV64SaveByte

noncomputable section
namespace Quic.CertExts.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes Heap Block Write readLE)
open Quic.HeapFree.Registered (Event inside returnPC)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.CertExts.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)

set_option maxRecDepth 25000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {load : Load .linuxRV} {s t : RAMMachine}



variable {d : Target} {i start : Nat} {critical : Bool}
variable {x y z : UInt8}

structure Triple (a : Invocation) (s : RAMMachine) (d : Target) (i : Nat) (x y z : UInt8) : Prop where
  ready : Ready a s 516 i (d.count+1)
  limit : HasWord s 20 (BitVec.ofNat 64 d.stop)
  widthWord : HasWord s 24 (3#64)
  first : HasWord s 6 (x.toBitVec.setWidth 64)
  second : HasWord s 7 (y.toBitVec.setWidth 64)
  third : HasWord s 28 (z.toBitVec.setWidth 64)

def takeThreeLog (b : Buffers) (d : Target) : List Event :=
  [⟨b.entry + 500,4,[]⟩,
   ⟨b.entry + 504,4,[(.read,inputAt b (d.pos+0),1)]⟩,
   ⟨b.entry + 508,4,[(.read,inputAt b (d.pos+1),1)]⟩,
   ⟨b.entry + 512,4,[(.read,inputAt b (d.pos+2),1)]⟩]

theorem takeThreeScope (e : Loaded load a) {d : Target} (fit : d.pos+3 ≤ a.b.extent) :
    Scoped .linuxRV a.b (takeThreeLog a.b d) := by
  have g := e.geometry
  have len : (a.b.code .linuxRV).size = 616 := rfl
  refine Scoped.cons (g.observed (d := 500) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 504) (w := 4) (by rw [len];decide) (by decide) (singleAccess (show Allowed .linuxRV a.b (.read,inputAt a.b (d.pos+0),1) from .inr (.inl (g.windowRead (i := d.pos+0) (by omega)))))) ?_
  refine Scoped.cons (g.observed (d := 508) (w := 4) (by rw [len];decide) (by decide) (singleAccess (show Allowed .linuxRV a.b (.read,inputAt a.b (d.pos+1),1) from .inr (.inl (g.windowRead (i := d.pos+1) (by omega)))))) ?_
  refine Scoped.cons (g.observed (d := 512) (w := 4) (by rw [len];decide) (by decide) (singleAccess (show Allowed .linuxRV a.b (.read,inputAt a.b (d.pos+2),1) from .inr (.inl (g.windowRead (i := d.pos+2) (by omega)))))) ?_
  exact Scoped.empty

theorem takeThree (e : Loaded load a) (c : Posted a s 500 d i start critical)
    (size : d.width = 3) (data : Series a.b (original a) d.pos [x,y,z]) :
    ∃ t, Runs a (takeThreeLog a.b d) s t ∧ bytes a t = bytes a s ∧ Triple a t d i x y z := by
  have h := c.ready.active
  have b := c.ready
  have wd := c.widthWord
  rw [size] at wd
  have v0 : Sample a.b (original a) (d.pos+0) x := data.point 0 (by simp)
  have v1 : Sample a.b (original a) (d.pos+1) y := data.point 1 (by simp)
  have v2 : Sample a.b (original a) (d.pos+2) z := data.point 2 (by simp)
  have p176 : At (a := a) load s 500 := ⟨by rw [←e.entry];exact h.pc,h.frame.1⟩
  have lhs176 : HasWord s 9 (a.b.base) := b.base
  have rhs176 : HasWord s 23 (BitVec.ofNat 64 d.pos) := c.first
  obtain ⟨r176,p177⟩ := one_add e p176 (by decide) (lhs := 9) (rhs := 23) (dst := 5)
    (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ _ lhs176 rhs176 rfl
  let u177 := regStep load.actualEntry 500 s 5 (inputAt a.b d.pos)
  change At (a := a) load u177 504 at p177
  have ptr0 : HasWord u177 5 (inputAt a.b d.pos) := word_set (n := 5) (validReg _ (by decide)) _
  have see0 : reg u177 .x5 = inputAt a.b (d.pos+0) := by
    change u177.regs.get? .x5 = some (inputAt a.b d.pos) at ptr0
    have eq : reg u177 .x5 = inputAt a.b d.pos := by simp [reg,ptr0]
    rw [eq];rfl
  have grant0 : canRead a.b (inputAt a.b (d.pos+0)) 1 :=
    ⟨.inl rfl,Nat.mod_one _,.inr (.inl (e.geometry.windowRead v0.fits))⟩
  obtain ⟨r177,p178⟩ := one_load1 e p177 (by decide) (src := 5) (dst := 6)
    (.inr (validReg _ (by decide))) (validReg _ (by decide)) _ ptr0 0 rfl (inputAt a.b (d.pos+0))
    (byteOffset _ _ 0) grant0 (.inl (by simp [xreg,duringCall,volatileReg,ScratchRegister]))
  have val0 := sourceByte (s := u177) e v0 h.bank
  rw [val0] at r177 p178
  let u178 := regStep load.actualEntry 504 u177 6 (x.toBitVec.setWidth 64)
  change At (a := a) load u178 508 at p178
  have ptr1 : HasWord u178 5 (inputAt a.b d.pos) := (word_set (n := 5) (validReg _ (by decide)) _).regKeep (by decide)
  have see1 : reg u178 .x5 + 1 = inputAt a.b (d.pos+1) := by
    change u178.regs.get? .x5 = some (inputAt a.b d.pos) at ptr1
    have eq : reg u178 .x5 = inputAt a.b d.pos := by simp [reg,ptr1]
    rw [eq];exact byteOffset _ _ 1
  have grant1 : canRead a.b (inputAt a.b (d.pos+1)) 1 :=
    ⟨.inl rfl,Nat.mod_one _,.inr (.inl (e.geometry.windowRead v1.fits))⟩
  obtain ⟨r178,p179⟩ := one_load1 e p178 (by decide) (src := 5) (dst := 7)
    (.inr (validReg _ (by decide))) (validReg _ (by decide)) _ ptr1 1 rfl (inputAt a.b (d.pos+1))
    (byteOffset _ _ 1) grant1 (.inl (by simp [xreg,duringCall,volatileReg,ScratchRegister]))
  have val1 := sourceByte (s := u178) e v1 h.bank
  rw [val1] at r178 p179
  let u179 := regStep load.actualEntry 508 u178 7 (y.toBitVec.setWidth 64)
  change At (a := a) load u179 512 at p179
  have ptr2 : HasWord u179 5 (inputAt a.b d.pos) := ((word_set (n := 5) (validReg _ (by decide)) _).regKeep (by decide)).regKeep (by decide)
  have see2 : reg u179 .x5 + 2 = inputAt a.b (d.pos+2) := by
    change u179.regs.get? .x5 = some (inputAt a.b d.pos) at ptr2
    have eq : reg u179 .x5 = inputAt a.b d.pos := by simp [reg,ptr2]
    rw [eq];exact byteOffset _ _ 2
  have grant2 : canRead a.b (inputAt a.b (d.pos+2)) 1 :=
    ⟨.inl rfl,Nat.mod_one _,.inr (.inl (e.geometry.windowRead v2.fits))⟩
  obtain ⟨r179,p180⟩ := one_load1 e p179 (by decide) (src := 5) (dst := 28)
    (.inr (validReg _ (by decide))) (validReg _ (by decide)) _ ptr2 2 rfl (inputAt a.b (d.pos+2))
    (byteOffset _ _ 2) grant2 (.inl (by simp [xreg,duringCall,volatileReg,ScratchRegister]))
  have val2 := sourceByte (s := u179) e v2 h.bank
  rw [val2] at r179 p180
  let u180 := regStep load.actualEntry 512 u179 28 (z.toBitVec.setWidth 64)
  change At (a := a) load u180 516 at p180
  have path := r176.append (r177.append (r178.append (r179)))
  simp only [observe,e.width,see0,see1,see2,List.cons_append,List.nil_append] at path
  have kept : Kept s u180 := by
    constructor <;> intro v hv <;> exact ((((hv).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)
  have live := kept.live (pc := 516) h (by rw [e.link.current];exact p180.pc)
    (h.frame.mem p180.frame rfl) h.bank
  refine ⟨u180,?_,rfl,kept.ready b live,kept.limit _ c.limit,kept.width _ wd,?_,?_,?_⟩
  · unfold takeThreeLog;rw [e.link.current];exact path
  · exact ((word_set (n := 6) (validReg _ (by decide)) _).regKeep (by decide)).regKeep (by decide)
  · exact (word_set (n := 7) (validReg _ (by decide)) _).regKeep (by decide)
  · exact word_set (n := 28) (validReg _ (by decide)) _

end Quic.CertExts.RISCV64
