import Proofs.QuicFrameAckRISCV64Setup
import Proofs.QuicFrameAckRISCV64ResultSites
import Proofs.QuicFrameAckRISCV64RestoreFrame
import Proofs.QuicFrameAckOutput

noncomputable section
namespace Quic.FrameAck.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView)
open Quic.Baseline (Region Equal)
open Quic.HeapFree.Registered (inside)
open Quic.Put24.Contract (Load)
open Quic.FrameAck.Registered
open Quic.StreamFree.Registered (wordAt submem subvalid)
open Quic.HeapAlloc.Registered (inside_offset offset_in)
open Quic.TPRead.Registered (readsImage)
open Quic.Lookup (atByte)

set_option maxRecDepth 30000
set_option maxHeartbeats 7000000


open Quic.HeapFree.Registered (Event)


variable {l : Load .linuxRV} {a : Invocation} {s : RAMMachine} {next err : Address}

structure AtResult (l : Load .linuxRV) (a : Invocation) (s : RAMMachine) (i : Nat) (origin : RAMMachine := a.initial) : Prop where
  pc : At (origin := origin) (a := a) l s i
  sp : HasWord s 2 (a.b.fp .linuxRV)
  bank : Saved .linuxRV a.b (bytes a s) (held a)

theorem Active.result {q : Input} {i : Nat}
    (h : Active l a q s i) (bank : Saved .linuxRV a.b (bytes a s) (held a)) :
    AtResult l a s i :=
  ⟨h.atSite,h.sp,bank⟩

theorem AtResult.kept {origin : RAMMachine} {i : Nat} (h : AtResult (origin := origin) l a s i)
    (e : Loaded l a) {t : Quic.HeapAlloc.Bytes}
    (out : t = finishBytes a.b (bytes a s) next err) :
    Saved .linuxRV a.b t (saved a.initial) := by
  refine finishSaved h.bank.tail.tail e.geometry ?_ out
  intro j w mem
  have fs : Registered.frame .linuxRV = 240 := by rfl
  simp only [saved,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at mem
  rw [fs];omega

def resultLog (b : Buffers) : List Event :=
  [⟨address b.entry 494,fetchWidth (address b.entry 494) 494,[(.read,cell .linuxRV b 224,8)]⟩,
   ⟨address b.entry 496,fetchWidth (address b.entry 496) 496,[(.write,b.result,8)]⟩,
   ⟨address b.entry 500,fetchWidth (address b.entry 500) 500,[(.write,b.result+8,8)]⟩,
   ⟨address b.entry 504,fetchWidth (address b.entry 504) 504,[]⟩]

theorem resultScope (e : Loaded l a) : Scoped .linuxRV a.b (resultLog a.b) := by
  have g := e.geometry
  have fw (j : Nat) : 0 < fetchWidth (address a.b.entry j) j ∧ fetchWidth (address a.b.entry j) j ≤ 4 := by
    unfold fetchWidth;split <;> decide
  refine Scoped.cons (g.observed (d := 494) (by change 494+_ ≤ 536;have := (fw 494).2;omega) (fw 494).1
    (singleAccess (x := (.read,cell .linuxRV a.b 224,8)) (show reads .linuxRV a.b (cell .linuxRV a.b 224) 8 from
      .inr (.inr (.inr (.inr (g.frameRead (d := 224) (by decide) (by decide)))))))) ?_
  refine Scoped.cons (g.observed (d := 496) (by change 496+_ ≤ 536;have := (fw 496).2;omega) (fw 496).1
    (singleAccess (x := (.write,a.b.result,8)) g.outputWrite)) ?_
  refine Scoped.cons (g.observed (d := 500) (by change 500+_ ≤ 536;have := (fw 500).2;omega) (fw 500).1
    (singleAccess (x := (.write,a.b.result+8,8)) g.outputWriteHigh)) ?_
  refine Scoped.cons (g.observed (d := 504) (by change 504+_ ≤ 536;have := (fw 504).2;omega) (fw 504).1 noAccess) ?_
  exact .empty

theorem publish {origin : RAMMachine} (e : Loaded l a) (h : AtResult (origin := origin) l a s 494)
    (lo : HasWord s 5 next) (hi : HasWord s 11 err)
    (c : Children RAMMachine) :
    ∃ t, Route engine .linuxRV a.b c (((resultLog a.b) ++ restoreLog a.b).map Observation.step) s t ∧
      restores a t ∧ HasWord t 10 0 ∧
      bytes a t = finishBytes a.b (bytes a s) next err := by
  have g := e.geometry
  have bank := h.bank.value 224 a.b.result (by simp [held])
  have p0 := h.pc
  have slot := wordSlot (a := a) g (d := 224) (by decide) (by decide)
  have val : mappedBytes (mapping a s) (cell .linuxRV a.b 224) 8 = a.b.result :=
    (mappedWord slot.2 rfl).trans bank
  obtain ⟨mv0,p1⟩ := one_load8 e p0 (src := 2) (dst := 6) (by decide +kernel)
    (inst494 s (e.controls _ p0.frame).2.1)
    (.inr (validReg _ (by decide))) (validReg _ (by decide)) _ h.sp 224 rfl
    (cell .linuxRV a.b 224) rfl
    ⟨by decide,slot.1.2.1,.inr (.inr (.inr (.inr (g.frameRead (d := 224) (by decide) (by decide)))))⟩
    (.inl (by simp [xreg,duringCall,volatileReg,ScratchRegister]))
  rw [val] at mv0 p1
  let u1 := regStep l.actualEntry 494 s 6 a.b.result
  change At (origin := origin) (a := a) l u1 496 at p1
  have r0 := mv0.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 494,
    fetchWidth (address l.actualEntry 494) 494,[(.read,reg s .x2+224,8)]⟩] s u1 at r0
  rw [← e.located.entry,reg2 h.sp] at r0
  have ptr : HasWord u1 6 a.b.result := word_set (validReg _ (by decide)) _
  have addr : reg u1 .x6 = a.b.result := by
    change u1.regs.get? .x6 = some a.b.result at ptr
    simp [reg,ptr]
  have ok1 : canWrite a.b a.b.result 8 ∧ a.b.result.toNat+8 ≤ 2^64 :=
    ⟨⟨by decide,g.aligned _ (by simp),g.outputWrite⟩,subvalid g.output g.outputLow⟩
  let u2 := storeStep l.actualEntry 496 u1 (a.physical a.b.result) 8 (next.setWidth (8*8))
  have lo' : HasWord u1 5 next := lo.regKeep (by decide)
  obtain ⟨mv1,p2⟩ := one_store8 e p1 (base := 6) (src := 5) (by decide +kernel)
    (inst496 u1 (e.controls _ p1.frame).2.2) (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide)))
    _ next a.b.result ptr lo' 0 rfl (by change a.b.result+0 = _;simp) ok1.1 ok1.1.2.1
  change At (origin := origin) (a := a) l u2 500 at p2
  have r1 := mv1.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 496,
    fetchWidth (address l.actualEntry 496) 496,[(.write,reg u1 .x6,8)]⟩] u1 u2 at r1
  rw [← e.located.entry,addr] at r1
  have align : (a.b.result+8).toNat%8 = 0 := by
    rw [g.outputPos]
    have := g.aligned a.b.result (by simp)
    omega
  have ok2 : canWrite a.b (a.b.result+8) 8 ∧ (a.b.result+8).toNat+8 ≤ 2^64 :=
    ⟨⟨by decide,align,g.outputWriteHigh⟩,subvalid g.output g.outputHigh⟩
  let u3 := storeStep l.actualEntry 500 u2 (a.physical (a.b.result+8)) 8 (err.setWidth (8*8))
  have hi' : HasWord u1 11 err := hi.regKeep (by decide)
  have ptr2 : HasWord u2 6 a.b.result := ptr.storeKeep
  have addr2 : reg u2 .x6 = a.b.result := by
    change u2.regs.get? .x6 = some a.b.result at ptr2
    simp [reg,ptr2]
  obtain ⟨mv2,p3⟩ := one_store8 e p2 (base := 6) (src := 11) (by decide +kernel)
    (inst500 u2 (e.controls _ p2.frame).2.2) (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide)))
    _ err (a.b.result+8) ptr2 hi'.storeKeep 8 rfl rfl ok2.1 ok2.1.2.1
  change At (origin := origin) (a := a) l u3 504 at p3
  have r2 := mv2.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 500,
    fetchWidth (address l.actualEntry 500) 500,[(.write,reg u2 .x6+8,8)]⟩] u2 u3 at r2
  rw [← e.located.entry,addr2] at r2
  obtain ⟨mv3,p4⟩ := one_addi e p3 (src := 0) (dst := 10) (by decide +kernel)
    (inst504 u3 (e.controls _ p3.frame).2.1) (.inl rfl) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) 0 rfl 0 rfl
  let u4 := regStep l.actualEntry 504 u3 10 0
  change At (origin := origin) (a := a) l u4 506 at p4
  have r3 := mv3.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 504,
    fetchWidth (address l.actualEntry 504) 504,[]⟩] u3 u4 at r3
  rw [← e.located.entry] at r3
  have out : bytes a u4 = finishBytes a.b (bytes a s) next err := by
    have w1 := slot_store (off := 496) (w := next) (s := u1) e ok1
    have w2 := slot_store (off := 500) (w := err) (s := u2) e ok2
    change bytes a u2 = _ at w1
    rw [w1] at w2
    exact w2
  have sp4 : HasWord u4 2 (a.b.fp .linuxRV) := by
    apply HasWord.regKeep _ (by decide)
    apply HasWord.storeKeep
    apply HasWord.storeKeep
    exact h.sp.regKeep (by decide)
  have ready : Ready (origin := origin) l a u4 := ⟨p4,sp4,h.kept e out⟩
  have path : Path engine .linuxRV a.b (resultLog a.b) s u4 :=
    r0.append (r1.append (r2.append r3))
  obtain ⟨t,tail,restored,status,same⟩ := epilogue e ready c (status := 0) (word_set (validReg _ (by decide)) _)
  rw [List.map_append]
  exact ⟨t,(Route.block path (resultScope e)).append tail,restored,status,same.trans out⟩

end Quic.FrameAck.RISCV64
