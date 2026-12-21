import Proofs.QuicStreamTellOpenMemory
import Proofs.QuicStreamTellRISCV64OpenEndSites

noncomputable section
namespace Quic.StreamTell.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load Profile)
open Quic.StreamTell.Registered
open Quic.StreamFree.Registered (wordAt written submem subvalid)
open Quic.HeapAlloc.Registered (offset_nat)

set_option maxRecDepth 50000
set_option maxHeartbeats 16000000

variable {l : Load .linuxRV} {a : Invocation} {s : RAMMachine}

open Quic.RISCV64.WordRAM
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_in)
open Quic.StreamFree.Registered (subvalid subinside submem)
variable {m : Bytes}

variable {j : NoticeSite} {slots : List (Nat × Address)}

variable {kind : Address} {count n : Nat}

variable {inner : Load .linuxRV} {mode : OpenMode}

variable {q : Request} {f : Address}

def finishOpenLog (b : Buffers) (count : Nat) : List Event :=
  [⟨address b.entry 158,fetchWidth (address b.entry 158) 158,[(.read,b.stream+40,8)]⟩,
   ⟨address b.entry 162,fetchWidth (address b.entry 162) 162,[(.write,actionRecord b count+32,8)]⟩,
   ⟨address b.entry 166,fetchWidth (address b.entry 166) 166,[(.read,b.stream+48,8)]⟩,
   ⟨address b.entry 170,fetchWidth (address b.entry 170) 170,[]⟩,
   ⟨address b.entry 174,fetchWidth (address b.entry 174) 174,[(.write,b.stream+48,8)]⟩]

theorem finishOpenScope (e : Loaded l a) (fields : OpenFields a.b m q count f) :
    Scoped .linuxRV a.b (finishOpenLog a.b count) := by
  have g := e.geometry
  have rd40 : reads .linuxRV a.b (a.b.stream+40) 8 := .inl (g.streamRead (d := 40) (by decide) (by decide))
  have rd48 : reads .linuxRV a.b (a.b.stream+48) 8 := .inl (g.streamRead (d := 48) (by decide) (by decide))
  have wr32 : writes .linuxRV a.b (actionRecord a.b count+32) 8 := .inr (.inl (fields.destination g).1)
  have wr48 : writes .linuxRV a.b (a.b.stream+48) 8 := .inl (g.streamRead (d := 48) (by decide) (by decide))
  have fw (j : Nat) : 0 < fetchWidth (address a.b.entry j) j ∧ fetchWidth (address a.b.entry j) j ≤ 4 := by
    unfold fetchWidth;split <;> decide
  refine Scoped.cons (g.observed (d := 158) (w := fetchWidth (address a.b.entry 158) 158)
    (by change 158+_ ≤ 900;have := (fw 158).2;omega) (fw 158).1 (singleAccess (x := (.read,a.b.stream+40,8)) rd40)) ?_
  refine Scoped.cons (g.observed (d := 162) (w := fetchWidth (address a.b.entry 162) 162)
    (by change 162+_ ≤ 900;have := (fw 162).2;omega) (fw 162).1 (singleAccess (x := (.write,actionRecord a.b count+32,8)) wr32)) ?_
  refine Scoped.cons (g.observed (d := 166) (w := fetchWidth (address a.b.entry 166) 166)
    (by change 166+_ ≤ 900;have := (fw 166).2;omega) (fw 166).1 (singleAccess (x := (.read,a.b.stream+48,8)) rd48)) ?_
  refine Scoped.cons (g.observed (d := 170) (w := fetchWidth (address a.b.entry 170) 170)
    (by change 170+_ ≤ 900;have := (fw 170).2;omega) (fw 170).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 174) (w := fetchWidth (address a.b.entry 174) 174)
    (by change 174+_ ≤ 900;have := (fw 174).2;omega) (fw 174).1 (singleAccess (x := (.write,a.b.stream+48,8)) wr48)) ?_
  exact .empty

theorem finishOpen (e : Loaded l a) (act : Active l a s (callOffset .openConn + 4))
    (ptr : RecordPointer .openConn s (actionRecord a.b count))
    (fields : OpenFields a.b m q count f)
    (bank : Installed .linuxRV a.b (handleFields a.b m q count) (bytes a s) slots) :
    ∃ t, Path engine .linuxRV a.b (finishOpenLog a.b count) s t ∧
      Active l a t 178 ∧ Installed .linuxRV a.b (opened a.b m q count f) (bytes a t) slots := by
  have g := e.geometry
  have rd40 := g.streamRead (d := 40) (n := 8) (by decide) (by decide)
  have rd48 := g.streamRead (d := 48) (n := 8) (by decide) (by decide)
  have dst := (fields.destination g).1
  have p0 : At (a := a) l s 158 := act.atSite
  have place : s.regs.get? .x18 = some a.b.stream := act.stream
  have base : reg s .x18 = a.b.stream := by simp [reg,place]
  have arg : HasWord s 19 (actionRecord a.b count) := ptr
  have tagFit : (a.b.stream+40).toNat+8 ≤ 2^64 := subvalid g.state rd40
  have val0 := (mappedWord (a := a) (s := s) tagFit rfl).trans (fields.tagWord g bank)
  have word40 : canRead a.b (a.b.stream+40) 8 :=
    ⟨by decide,g.streamAligned (d := 40) (by decide) (by decide),.inl rd40⟩
  obtain ⟨mv0,p1⟩ := one_load8 e p0 (src := 18) (dst := 5) (by decide +kernel)
    (inst158 s (e.controls _ p0.frame).2.2)
    (.inr (validReg _ (by decide))) (validReg _ (by decide)) _ act.stream 40 rfl
    (a.b.stream+40) rfl word40 (.inl (by simp [xreg,duringCall,volatileReg,ScratchRegister]))
  rw [val0] at mv0 p1
  let u1 := regStep l.actualEntry 158 s 5 q.tag
  change At (a := a) l u1 162 at p1
  have r0 := mv0.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 158,
    fetchWidth (address l.actualEntry 158) 158,[(.read,reg s .x18+40,8)]⟩] s u1 at r0
  rw [← e.located.entry,base] at r0
  have h1 : HasWord u1 5 q.tag := word_set (validReg _ (by decide)) _
  have ptr1 : HasWord u1 19 (actionRecord a.b count) := arg.regKeep (by decide)
  have reg1 : u1.regs.get? .x19 = some (actionRecord a.b count) := ptr1
  have place1 : reg u1 .x19 = actionRecord a.b count := by simp [reg,reg1]
  have can1 : canWrite a.b (actionRecord a.b count + 32) 8 :=
    ⟨by decide,(fields.destination g).2,.inr (.inl dst)⟩
  obtain ⟨mv1,p2⟩ := one_store8 e p1 (base := 19) (src := 5) (by decide +kernel)
    (inst162 u1 (e.controls _ p1.frame).2.2) (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide)))
    _ _ (actionRecord a.b count+32) ptr1 h1 32 rfl rfl can1 can1.2.1
  let u2 := storeStep l.actualEntry 162 u1 (a.physical (actionRecord a.b count+32)) 8 (q.tag.setWidth (8*8))
  change At (a := a) l u2 166 at p2
  have r1 := mv1.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 162,
    fetchWidth (address l.actualEntry 162) 162,[(.write,reg u1 .x19+32,8)]⟩] u1 u2 at r1
  rw [← e.located.entry,place1] at r1
  have mem : bytes a u2 = written (bytes a s) (actionRecord a.b count+32) q.tag :=
    slot_store (off := 162) (s := u1) e ⟨can1,subvalid g.list dst⟩
  have after := bank.writeList g dst mem
  have word := fields.flagsWord g bank mem
  have keep (i : Nat) (v : Address) (h : HasWord s i v) (ok : xreg i ≠ xreg 5) :
      HasWord u2 i v := (h.regKeep ok).storeKeep
  clear_value u2
  have ptr2 := keep _ _ act.stream (by decide)
  have reg2' : u2.regs.get? .x18 = some a.b.stream := ptr2
  have place2 : reg u2 .x18 = a.b.stream := by simp [reg,reg2']
  have flagsFit : (a.b.stream+48).toNat+8 ≤ 2^64 := subvalid g.state rd48
  have val2 := (mappedWord (a := a) (s := u2) flagsFit rfl).trans word
  have word48 : canRead a.b (a.b.stream+48) 8 :=
    ⟨by decide,g.streamAligned (d := 48) (by decide) (by decide),.inl rd48⟩
  obtain ⟨mv2,p3⟩ := one_load8 e p2 (src := 18) (dst := 5) (by decide +kernel)
    (inst166 u2 (e.controls _ p2.frame).2.2)
    (.inr (validReg _ (by decide))) (validReg _ (by decide)) _ ptr2 48 rfl
    (a.b.stream+48) rfl word48 (.inl (by simp [xreg,duringCall,volatileReg,ScratchRegister]))
  rw [val2] at mv2 p3
  let u3 := regStep l.actualEntry 166 u2 5 f
  change At (a := a) l u3 170 at p3
  have r2 := mv2.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 166,
    fetchWidth (address l.actualEntry 166) 166,[(.read,reg u2 .x18+48,8)]⟩] u2 u3 at r2
  rw [← e.located.entry,place2] at r2
  have h3 : HasWord u3 5 f := word_set (validReg _ (by decide)) _
  obtain ⟨mv3,p4⟩ := one_andi e p3 (src := 5) (dst := 5) (by decide +kernel)
    (inst170 u3 (e.controls _ p3.frame).2.2)
    (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ h3 (-3) rfl
  let u4 := regStep l.actualEntry 170 u3 5 (f &&& ~~~2)
  change At (a := a) l u4 174 at p4
  have r3 := mv3.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 170,
    fetchWidth (address l.actualEntry 170) 170,[]⟩] u3 u4 at r3
  rw [← e.located.entry] at r3
  have h4 : HasWord u4 5 (f &&& ~~~2) := word_set (validReg _ (by decide)) _
  have ptr4 : HasWord u4 18 a.b.stream := (ptr2.regKeep (by decide)).regKeep (by decide)
  have reg4 : u4.regs.get? .x18 = some a.b.stream := ptr4
  have place4 : reg u4 .x18 = a.b.stream := by simp [reg,reg4]
  have can4 : canWrite a.b (a.b.stream+48) 8 := ⟨by decide,word48.2.1,.inl rd48⟩
  obtain ⟨mv4,p5⟩ := one_store8 e p4 (base := 18) (src := 5) (by decide +kernel)
    (inst174 u4 (e.controls _ p4.frame).2.2) (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide)))
    _ _ (a.b.stream+48) ptr4 h4 48 rfl rfl can4 can4.2.1
  let u5 := storeStep l.actualEntry 174 u4 (a.physical (a.b.stream+48)) 8 ((f &&& ~~~2).setWidth (8*8))
  change At (a := a) l u5 178 at p5
  have r4 := mv4.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 174,
    fetchWidth (address l.actualEntry 174) 174,[(.write,reg u4 .x18+48,8)]⟩] u4 u5 at r4
  rw [← e.located.entry,place4] at r4
  have done : bytes a u5 = written (bytes a u2) (a.b.stream+48) (f &&& ~~~2) :=
    slot_store (off := 174) (s := u4) e ⟨can4,flagsFit⟩
  have final (i : Nat) (v : Address) (h : HasWord s i v) (ok : xreg i ≠ xreg 5) :
      HasWord u5 i v :=
    (((keep i v h ok).regKeep (dst := 5) ok).regKeep (dst := 5) ok).storeKeep
  exact ⟨u5,r0.append (r1.append (r2.append (r3.append r4))),
    ⟨p5,final _ _ act.sp (by decide),final _ _ act.arena (by decide),final _ _ act.actions (by decide),
      final _ _ act.stream (by decide),final _ _ act.connection (by decide),final _ _ act.freed (by decide)⟩,
    after.writeState g rd48 done⟩

end Quic.StreamTell.RISCV64
