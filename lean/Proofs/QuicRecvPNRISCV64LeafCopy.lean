import Proofs.QuicRecvPNRISCV64RemoveEntry

noncomputable section
namespace Quic.RecvPN.RISCV64
open LeanRV64D LeanRV64D.Functions
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.Put24.Contract (Load)
open Linked (addr)

set_option maxHeartbeats 350000

structure CopySite (im : Image) (off : Nat) where
  baseReg : GPR
  loReg : GPR
  hiReg : GPR
  loRead : BitVec 12
  hiRead : BitVec 12
  loWrite : BitVec 12
  hiWrite : BitVec 12
  baseNext : baseReg.reg ≠ .nextPC
  loNext : loReg.reg ≠ .nextPC
  hiNext : hiReg.reg ≠ .nextPC
  basePC : baseReg.reg ≠ .PC
  loPC : loReg.reg ≠ .PC
  hiPC : hiReg.reg ≠ .PC
  loScratch : ScratchRegister loReg.reg
  hiScratch : ScratchRegister hiReg.reg
  loSP : x2.reg ≠ loReg.reg
  hiSP : x2.reg ≠ hiReg.reg
  loSeen : x24.reg ≠ loReg.reg
  hiSeen : x24.reg ≠ hiReg.reg
  loLink : x1.reg ≠ loReg.reg
  hiLink : x1.reg ≠ hiReg.reg
  baseNotLo : baseReg.reg ≠ loReg.reg
  baseNotHi : baseReg.reg ≠ hiReg.reg
  loNotHi : loReg.reg ≠ hiReg.reg
  site0 : off ∈ im.code.starts
  site1 : off + 4 ∈ im.code.starts
  site2 : off + 8 ∈ im.code.starts
  site3 : off + 12 ∈ im.code.starts
  row0 : im.atInstruction off = some (4, .LOAD (loRead,baseReg.number,loReg.number,false,8))
  row1 : im.atInstruction (off + 4) = some (4, .LOAD (hiRead,baseReg.number,hiReg.number,false,8))
  row2 : im.atInstruction (off + 8) = some (4, .STORE (loWrite,loReg.number,baseReg.number,8))
  row3 : im.atInstruction (off + 12) = some (4, .STORE (hiWrite,hiReg.number,baseReg.number,8))

def copyInsertSite : CopySite .insert 42 where
  baseReg := x16
  loReg := x17
  hiReg := x5
  loRead := -16
  hiRead := -8
  loWrite := 0
  hiWrite := 8
  baseNext := by decide
  loNext := by decide
  hiNext := by decide
  basePC := by decide
  loPC := by decide
  hiPC := by decide
  loScratch := by simp [x17, ScratchRegister]
  hiScratch := by simp [x5, ScratchRegister]
  loSP := by decide
  hiSP := by decide
  loSeen := by decide
  hiSeen := by decide
  loLink := by decide
  hiLink := by decide
  baseNotLo := by decide
  baseNotHi := by decide
  loNotHi := by decide
  site0 := by decide
  site1 := by decide
  site2 := by decide
  site3 := by decide
  row0 := rfl
  row1 := rfl
  row2 := rfl
  row3 := rfl

def copyRemoveSite : CopySite .remove 32 where
  baseReg := x15
  loReg := x16
  hiReg := x17
  loRead := 0
  hiRead := 8
  loWrite := -16
  hiWrite := -8
  baseNext := by decide
  loNext := by decide
  hiNext := by decide
  basePC := by decide
  loPC := by decide
  hiPC := by decide
  loScratch := by simp [x16, ScratchRegister]
  hiScratch := by simp [x17, ScratchRegister]
  loSP := by decide
  hiSP := by decide
  loSeen := by decide
  hiSeen := by decide
  loLink := by decide
  hiLink := by decide
  baseNotLo := by decide
  baseNotHi := by decide
  loNotHi := by decide
  site0 := by decide
  site1 := by decide
  site2 := by decide
  site3 := by decide
  row0 := rfl
  row1 := rfl
  row2 := rfl
  row3 := rfl

def copyEvents {im : Image} {off : Nat} (l : Load .linuxRV) (source dest : Address) : List Access :=
  let base := im.base l
  [event (addr base off) 4 (some (source,8)),
   event (addr base (off + 4)) 4 (some (addr source 8,8)),
   event (addr base (off + 8)) 4 none (some (dest,8)),
   event (addr base (off + 12)) 4 none (some (addr dest 8,8))]

def copyWords (g : Guest) (s : RAMMachine) (source dest : Address) : ByteMemory :=
  wordStore (wordStore (bytesAt g s) dest.toNat (liveWord g s source).toNat)
    (addr dest 8).toNat (liveWord g s (addr source 8)).toNat

theorem copyAt {l : Load .linuxRV} {g : Guest} {im : Image} {off link : Nat} {s : RAMMachine}
    (loaded : Loaded l g) (plan : CopySite im off) (head : LeafFrame l g im off link s)
    (ptr : Address) (known : plan.baseReg.has s ptr) (source dest : Address)
    (e0 : ptr + sign_extend (m := 64) plan.loRead = source)
    (e1 : ptr + sign_extend (m := 64) plan.hiRead = addr source 8)
    (e2 : ptr + sign_extend (m := 64) plan.loWrite = dest)
    (e3 : ptr + sign_extend (m := 64) plan.hiWrite = addr dest 8)
    (read0 : MayRead g source) (read1 : MayRead g (addr source 8))
    (write0 : MayWrite g dest) (write1 : MayWrite g (addr dest 8))
    (fit0 : Fits g.layout.space dest 8) (fit1 : Fits g.layout.space (addr dest 8) 8)
    (wrap0 : dest.toNat + 8 ≤ 2^64) (wrap1 : (addr dest 8).toNat + 8 ≤ 2^64) :
    ∃ t, Fragment l g s (copyEvents (im := im) (off := off) l source dest) [] t ∧
      LeafFrame l g im (off + 16) link t ∧
      (∀ q < 2^64, bytesAt g t q = copyWords g s source dest q) ∧
      ∀ (r : GPR) (v : Address), r.reg ≠ .PC → r.reg ≠ .nextPC → r.reg ≠ plan.loReg.reg → r.reg ≠ plan.hiReg.reg →
        r.has s v → r.has t v := by
  let base := im.base l
  let lo := liveWord g s source
  let hi := liveWord g s (addr source 8)
  let a := afterRegister plan.loReg s (addr base off) 4 lo
  let b := afterRegister plan.hiReg a (addr base (off + 4)) 4 hi
  let c := afterStore g b (addr base (off + 8)) 4 dest lo
  let t := afterStore g c (addr base (off + 12)) 4 (addr dest 8) hi
  have step0 := loadAt (width := 4) loaded head.site plan.baseReg plan.loReg plan.loRead ptr known
    plan.baseNext plan.loNext plan.site0 plan.row0 (by rw [e0]; exact read0)
  rw [e0] at step0
  have ha : LeafFrame l g im (off + 4) link a :=
    head.regular (width := 4) _ _ plan.loScratch plan.loSP plan.loSeen plan.loLink
  have aBase : plan.baseReg.has a ptr :=
    afterRegisterOther _ _ _ _ _ _ _ plan.basePC plan.baseNext plan.baseNotLo known
  have step1 := loadAt (width := 4) loaded ha.site plan.baseReg plan.hiReg plan.hiRead ptr aBase
    plan.baseNext plan.hiNext plan.site1 plan.row1 (by rw [e1]; exact read1)
  rw [e1, show liveWord g a (addr source 8) = hi from rfl] at step1
  have hb : LeafFrame l g im (off + 8) link b :=
    ha.regular (width := 4) _ _ plan.hiScratch plan.hiSP plan.hiSeen plan.hiLink
  have bBase : plan.baseReg.has b ptr :=
    afterRegisterOther _ _ _ _ _ _ _ plan.basePC plan.baseNext plan.baseNotHi aBase
  have aLo : plan.loReg.has a lo := afterRegisterKnown _ _ _ _ _ plan.loPC
  have bLo : plan.loReg.has b lo :=
    afterRegisterOther _ _ _ _ _ _ _ plan.loPC plan.loNext plan.loNotHi aLo
  have bHi : plan.hiReg.has b hi := afterRegisterKnown _ _ _ _ _ plan.hiPC
  have step2 := storeAt (width := 4) loaded hb.site plan.baseReg plan.loReg plan.loWrite ptr lo
    bBase bLo plan.baseNext plan.loNext plan.site2 plan.row2 (by rw [e2]; exact write0)
  rw [e2] at step2
  have hc : LeafFrame l g im (off + 12) link c := hb.store (width := 4) loaded _ _ write0 fit0
  have cBase : plan.baseReg.has c ptr :=
    afterStoreKnown _ _ _ _ _ _ _ _ plan.basePC plan.baseNext bBase
  have cHi : plan.hiReg.has c hi :=
    afterStoreKnown _ _ _ _ _ _ _ _ plan.hiPC plan.hiNext bHi
  have step3 := storeAt (width := 4) loaded hc.site plan.baseReg plan.hiReg plan.hiWrite ptr hi
    cBase cHi plan.baseNext plan.hiNext plan.site3 plan.row3 (by rw [e3]; exact write1)
  rw [e3] at step3
  refine ⟨t, ((step0.append step1).append step2).append step3,
    hc.store (width := 4) loaded _ _ write1 fit1, ?_, ?_⟩
  · intro q valid
    have step0 := afterStoreBytes loaded b (addr base (off + 8)) 4 write0 wrap0 lo
    have step1 := afterStoreBytes loaded c (addr base (off + 12)) 4 write1 wrap1 hi q valid
    rw [step1]
    unfold copyWords wordStore
    have atQ := step0 q valid
    unfold wordStore at atQ
    rw [atQ]
    rfl
  · intro r v npc nn nlo nhi hr
    exact afterStoreKnown _ _ _ _ _ _ _ _ npc nn (afterStoreKnown _ _ _ _ _ _ _ _ npc nn
      (afterRegisterOther _ _ _ _ _ _ _ npc nn nhi
        (afterRegisterOther _ _ _ _ _ _ _ npc nn nlo hr)))

end Quic.RecvPN.RISCV64
