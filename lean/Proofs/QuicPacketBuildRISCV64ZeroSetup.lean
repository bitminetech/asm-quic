import Proofs.QuicPacketBuildRISCV64ZeroSites
import Proofs.QuicPacketBuildSelection

noncomputable section
namespace Quic.PacketBuild.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load Profile)
open Quic.PacketBuild.Registered
open Quic.StreamFree.Registered (wordAt written submem subvalid)
open Quic.HeapAlloc.Registered (offset_nat)

set_option maxRecDepth 50000
set_option maxHeartbeats 7000000

variable {l : Load .linuxRV} {a : Invocation} {s : RAMMachine}

open Quic.RISCV64.WordRAM
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_in)
open Quic.StreamFree.Registered (subvalid subinside submem)
variable {m : Bytes}

open Quic.StreamFree.Registered (wordAt)
theorem Active.regNext {i j off d : Nat} {n base v : Address} (h : Active l a s i n)
    (next : At (a := a) l (regStep base off s d v) j)
    (safe : d ∈ [5,6,7,10,11,12,13,14,15,16,17,22,23,24,26,27,28,29,30,31]) :
    Active l a (regStep base off s d v) j n := by
  refine ⟨next,h.sp.regKeep ?_,h.arena.regKeep ?_,h.packet.regKeep ?_,h.connection.regKeep ?_,h.cursor.regKeep ?_,h.output.regKeep ?_,h.space.regKeep ?_⟩
  all_goals simp at safe;rcases safe with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide

theorem Active.storeNext {i j : Nat} {n base p : Address}
    {off width : Nat} {data : BitVec (8*width)}
    (h : Active l a s i n)
    (next : At (a := a) l (storeStep base off s p width data) j) :
    Active l a (storeStep base off s p width data) j n :=
  ⟨next,h.sp.storeKeep,h.arena.storeKeep,h.packet.storeKeep,h.connection.storeKeep,h.cursor.storeKeep,h.output.storeKeep,h.space.storeKeep⟩

def zeroSetupLog (b : Buffers) : List Event :=
  [⟨address b.entry 56,fetchWidth (address b.entry 56) 56,[(.read,cell .linuxRV b 168,8)]⟩,
   ⟨address b.entry 58,fetchWidth (address b.entry 58) 58,[]⟩,
   ⟨address b.entry 60,fetchWidth (address b.entry 60) 60,[]⟩,
   ⟨address b.entry 62,fetchWidth (address b.entry 62) 62,[]⟩,
   ⟨address b.entry 64,fetchWidth (address b.entry 64) 64,[]⟩,
   ⟨address b.entry 68,fetchWidth (address b.entry 68) 68,[(.write,cell .linuxRV b 176,8)]⟩,
   ⟨address b.entry 70,fetchWidth (address b.entry 70) 70,[]⟩]

theorem zeroSetupScope (e : Loaded l a) : Scoped .linuxRV a.b (zeroSetupLog a.b) := by
  have g := e.geometry
  have fw (j : Nat) : 0 < fetchWidth (address a.b.entry j) j ∧ fetchWidth (address a.b.entry j) j ≤ 4 := by
    unfold fetchWidth;split <;> decide
  refine Scoped.cons (g.observed (d := 56)
    (by change 56 + _ ≤ 520;have := (fw 56).2;omega) (fw 56).1 (singleAccess
      (x := (.read,cell .linuxRV a.b 168,8)) (g.slotRead (i := 168) (by decide)))) ?_
  refine Scoped.cons (g.observed (d := 58)
    (by change 58 + _ ≤ 520;have := (fw 58).2;omega) (fw 58).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 60)
    (by change 60 + _ ≤ 520;have := (fw 60).2;omega) (fw 60).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 62)
    (by change 62 + _ ≤ 520;have := (fw 62).2;omega) (fw 62).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 64)
    (by change 64 + _ ≤ 520;have := (fw 64).2;omega) (fw 64).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 68)
    (by change 68 + _ ≤ 520;have := (fw 68).2;omega) (fw 68).1 (singleAccess
      (x := (.write,cell .linuxRV a.b 176,8)) (g.cellWrite (i := 176) (by decide)))) ?_
  refine Scoped.cons (g.observed (d := 70)
    (by change 70 + _ ≤ 520;have := (fw 70).2;omega) (fw 70).1 noAccess) ?_
  exact .empty

def zeroSlots (a : Invocation) :=
  (176,(160 : Address)) :: dataSlots a

theorem zeroSetup (e : Loaded l a) (h : Active l a s 56 (BitVec.ofNat 64 a.b.start))
    (bank : Installed .linuxRV a.b m (bytes a s)
      ((168,a.b.selection.offset)::dataSlots a)) :
    ∃ t, Path engine .linuxRV a.b (zeroSetupLog a.b) s t ∧
      Active l a t 72 (BitVec.ofNat 64 a.b.start) ∧
      Installed .linuxRV a.b m (bytes a t) (zeroSlots a) ∧
      HasWord t 10 a.b.packet ∧ HasWord t 11 (cell .linuxRV a.b 176) ∧
      HasWord t 24 a.b.sprec := by
  have g := e.geometry
  have fit := bank.cellValid g List.mem_cons_self
  have got := bank.value _ _ List.mem_cons_self
  have ok : canRead a.b (cell .linuxRV a.b 168) 8 :=
    ⟨by decide,g.cellAlign (d := 168) (by decide) (by decide),bank.cellRead g List.mem_cons_self⟩
  have value : mappedBytes (mapping a s) (cell .linuxRV a.b 168) 8 = a.b.selection.offset :=
    (mappedWord (a := a) (s := s) fit rfl).trans got
  have p0 := h.atSite
  obtain ⟨mv0,p1⟩ := one_load8 e p0 (src := 2) (dst := 10) (by decide +kernel)
    (inst56 s (e.controls _ p0.frame).2.1)
    (.inr (validReg _ (by decide))) (validReg _ (by decide)) _ h.sp 168 rfl (cell .linuxRV a.b 168) rfl ok (.inl (by simp [xreg,duringCall,volatileReg,ScratchRegister]))
  rw [value] at mv0 p1
  let u1 := regStep l.actualEntry 56 s 10 a.b.selection.offset
  change At (a := a) l u1 58 at p1
  have h1 := h.regNext p1 (by decide)
  have r0 := mv0.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 56,fetchWidth (address l.actualEntry 56) 56,
    [(.read,reg s .x2+168,8)]⟩] s u1 at r0
  rw [← e.located.entry,reg2 h.sp] at r0
  have v1 : HasWord u1 10 a.b.selection.offset := word_set (validReg _ (by decide)) _
  obtain ⟨mv1,p2⟩ := one_add e p1 (lhs := 10) (rhs := 9) (dst := 10) (by decide +kernel)
    (inst58 u1 (e.controls _ p1.frame).2.1)
    (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide))) (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ _ v1 h1.connection rfl
  rw [BitVec.add_comm a.b.selection.offset,g.selection.2] at mv1 p2
  let u2 := regStep l.actualEntry 58 u1 10 a.b.sprec
  change At (a := a) l u2 60 at p2
  have h2 := h1.regNext p2 (by decide)
  have r1 := mv1.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 58,fetchWidth (address l.actualEntry 58) 58,
    []⟩] u1 u2 at r1
  rw [← e.located.entry] at r1
  have v2 : HasWord u2 10 a.b.sprec := word_set (validReg _ (by decide)) _
  obtain ⟨mv2,p3⟩ := one_add e p2 (lhs := 0) (rhs := 10) (dst := 24) (by decide +kernel)
    (inst60 u2 (e.controls _ p2.frame).2.1)
    (.inl rfl) (.inr (validReg _ (by decide))) (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) 0 _ rfl v2 rfl
  rw [show (0 : Address) + a.b.sprec = a.b.sprec by simp] at mv2 p3
  let u3 := regStep l.actualEntry 60 u2 24 a.b.sprec
  change At (a := a) l u3 62 at p3
  have h3 := h2.regNext p3 (by decide)
  have r2 := mv2.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 60,fetchWidth (address l.actualEntry 60) 60,
    []⟩] u2 u3 at r2
  rw [← e.located.entry] at r2
  have v3 : HasWord u3 24 a.b.sprec := word_set (validReg _ (by decide)) _
  obtain ⟨mv3,p4⟩ := one_add e p3 (lhs := 0) (rhs := 21) (dst := 10) (by decide +kernel)
    (inst62 u3 (e.controls _ p3.frame).2.1)
    (.inl rfl) (.inr (validReg _ (by decide))) (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) 0 _ rfl h3.packet rfl
  rw [show (0 : Address) + a.b.packet = a.b.packet by simp] at mv3 p4
  let u4 := regStep l.actualEntry 62 u3 10 a.b.packet
  change At (a := a) l u4 64 at p4
  have h4 := h3.regNext p4 (by decide)
  have r3 := mv3.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 62,fetchWidth (address l.actualEntry 62) 62,
    []⟩] u3 u4 at r3
  rw [← e.located.entry] at r3
  have v4 : HasWord u4 10 a.b.packet := word_set (validReg _ (by decide)) _
  obtain ⟨mv4,p5⟩ := one_addi e p4 (src := 0) (dst := 11) (by decide +kernel)
    (inst64 u4 (e.controls _ p4.frame).2.2)
    (.inl rfl) (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) 0 rfl 160 rfl
  let u5 := regStep l.actualEntry 64 u4 11 160
  change At (a := a) l u5 68 at p5
  have h5 := h4.regNext p5 (by decide)
  have r4 := mv4.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 64,fetchWidth (address l.actualEntry 64) 64,
    []⟩] u4 u5 at r4
  rw [← e.located.entry] at r4
  have v5 : HasWord u5 11 160 := word_set (validReg _ (by decide)) _
  have slot := wordSlot (a := a) g (d := 176) (by decide) (by decide)
  obtain ⟨mv5,p6⟩ := one_store8 e p5 (base := 2) (src := 11) (by decide +kernel)
    (inst68 u5 (e.controls _ p5.frame).2.1)
    (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide))) _ _ (cell .linuxRV a.b 176) h5.sp v5 176 rfl rfl slot.1 slot.1.2.1
  let u6 := storeStep l.actualEntry 68 u5 (a.physical (cell .linuxRV a.b 176)) 8 ((160 : Address).setWidth (8*8))
  change At (a := a) l u6 70 at p6
  have h6 := h5.storeNext p6
  have r5 := mv5.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 68,fetchWidth (address l.actualEntry 68) 68,
    [(.write,reg u5 .x2+176,8)]⟩] u5 u6 at r5
  rw [← e.located.entry,reg2 h5.sp] at r5
  obtain ⟨mv6,p7⟩ := one_addi e p6 (src := 2) (dst := 11) (by decide +kernel)
    (inst70 u6 (e.controls _ p6.frame).2.1)
    (.inr (validReg _ (by decide))) (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ h6.sp 176 rfl
  let u7 := regStep l.actualEntry 70 u6 11 (cell .linuxRV a.b 176)
  change At (a := a) l u7 72 at p7
  have h7 := h6.regNext p7 (by decide)
  have r6 := mv6.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 70,fetchWidth (address l.actualEntry 70) 70,
    []⟩] u6 u7 at r6
  rw [← e.located.entry] at r6
  have v7 : HasWord u7 11 (cell .linuxRV a.b 176) := word_set (validReg _ (by decide)) _
  have mem := slot_store (off := 68) (w := 160) (s := u5) e slot
  have pushed := bank.drop.push (i := 176) (w := 160) g
    (by decide) (by decide) (by simp [dataSlots,saved]) mem
  refine ⟨u7,r0.append (r1.append (r2.append (r3.append (r4.append (r5.append (r6)))))),h7,pushed,?_,v7,?_⟩
  · apply HasWord.regKeep _ (by decide)
    apply HasWord.storeKeep
    exact v4.regKeep (by decide)
  · apply HasWord.regKeep _ (by decide)
    apply HasWord.storeKeep
    apply HasWord.regKeep _ (by decide)
    exact v3.regKeep (by decide)

end Quic.PacketBuild.RISCV64
