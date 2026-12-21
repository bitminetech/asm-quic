import Proofs.QuicPacketBuildRISCV64CheckCount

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

variable {n : Nat}

open Quic.TPRead.Registered (readsImage)

open Quic.AppFrames.Registered (Views)
variable {xs : List UInt8} {gap : Nat} {d : FrameMap .linuxRV} {t : RAMMachine} {es : FramesLog}

open Quic.StreamFree.Registered (wordAt written)

def publishLog (b : Buffers) : List Event :=
  [⟨address b.entry 472,fetchWidth (address b.entry 472) 472,[(.write,b.packet+16,8)]⟩,
   ⟨address b.entry 476,fetchWidth (address b.entry 476) 476,[(.read,b.sprec+8,8)]⟩,
   ⟨address b.entry 480,fetchWidth (address b.entry 480) 480,[]⟩,
   ⟨address b.entry 482,fetchWidth (address b.entry 482) 482,[(.write,b.sprec+8,8)]⟩]

theorem publishScope (e : Loaded l a) : Scoped .linuxRV a.b (publishLog a.b) := by
  have g := e.geometry
  have fw (j : Nat) : 0 < fetchWidth (address a.b.entry j) j ∧ fetchWidth (address a.b.entry j) j ≤ 4 := by
    unfold fetchWidth;split <;> decide
  refine Scoped.cons (g.observed (d := 472)
    (by change 472 + _ ≤ 520;have := (fw 472).2;omega) (fw 472).1 (singleAccess
      (x := (.write,a.b.packet+16,8)) (g.countWrite))) ?_
  refine Scoped.cons (g.observed (d := 476)
    (by change 476 + _ ≤ 520;have := (fw 476).2;omega) (fw 476).1 (singleAccess
      (x := (.read,a.b.sprec+8,8)) (g.numberRead))) ?_
  refine Scoped.cons (g.observed (d := 480)
    (by change 480 + _ ≤ 520;have := (fw 480).2;omega) (fw 480).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 482)
    (by change 482 + _ ≤ 520;have := (fw 482).2;omega) (fw 482).1 (singleAccess
      (x := (.write,a.b.sprec+8,8)) (numberWrite _ _))) ?_
  exact .empty

theorem publish (e : Loaded l a) (c : Pending l a s) (ne : payloadSize a.b (bytes a a.initial) ≠ 0) :
    ∃ t, Path engine .linuxRV a.b (publishLog a.b) s t ∧ AtReturn l a t := by
  have h := c.active
  have g := e.geometry
  let v := BitVec.ofNat 64 (payloadSize a.b (bytes a a.initial))
  have ok : canWrite a.b (a.b.packet+16) 8 :=
    ⟨by decide,g.packetWordAligned (i := 16) (by decide) (by decide),g.countWrite⟩
  obtain ⟨r0,p1⟩ := one_store8 e h.atSite (base := 21) (src := 5) (by decide +kernel)
    (inst472 s (e.controls _ h.atSite.frame).2.2)
    (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide))) _ v (a.b.packet+16) h.packet c.value 16 rfl
    rfl ok ok.2.1
  let u1 := storeStep l.actualEntry 472 s (a.physical (a.b.packet+16)) 8 (v.setWidth (8*8))
  change At (a := a) l u1 476 at p1
  have loc : reg s .x21 = a.b.packet := by
    have key : s.regs.get? .x21 = some a.b.packet := h.packet
    simp [reg,key]
  change Runs a [⟨address l.actualEntry 472,fetchWidth (address l.actualEntry 472) 472,
    [(.write,reg s .x21+16,8)]⟩] s u1 at r0
  rw [loc] at r0
  have h1 := h.storeNext p1
  have ptr : HasWord u1 24 a.b.sprec := c.sprec.storeKeep
  have count : bytes a u1 = counted a.b (bytes a s) (payloadSize a.b (bytes a a.initial)) :=
    slot_store (s := s) (off := 472) (w := v) e ⟨ok,g.writeValid g.countWrite⟩
  have number := c.reply.countedNumber g count
  have num : mappedBytes (mapping a u1) (a.b.sprec+8) 8 = a.b.number.toBitVec :=
    (mappedWord (subvalid g.state (g.spaceRead (i := 8) (by decide))) rfl).trans number
  obtain ⟨r1,p2⟩ := one_load8 e p1 (src := 24) (dst := 5) (by decide +kernel)
    (inst476 u1 (e.controls _ p1.frame).2.2)
    (.inr (validReg _ (by decide))) (validReg _ (by decide)) _ ptr 8 rfl (a.b.sprec+8) rfl
    ⟨by decide,g.numberAligned,g.numberRead⟩ (.inl (by simp [xreg,duringCall,volatileReg,ScratchRegister]))
  rw [num] at r1 p2
  let u2 := regStep l.actualEntry 476 u1 5 a.b.number.toBitVec
  change At (a := a) l u2 480 at p2
  have h2 := h1.regNext p2 (by decide)
  have sp2 : HasWord u2 24 a.b.sprec := ptr.regKeep (by decide)
  have pn : HasWord u2 5 a.b.number.toBitVec := word_set (validReg _ (by decide)) _
  have see : reg u1 .x24 = a.b.sprec := by
    have key : u1.regs.get? .x24 = some a.b.sprec := ptr
    simp [reg,key]
  change Runs a [⟨address l.actualEntry 476,fetchWidth (address l.actualEntry 476) 476,
    [(.read,reg u1 .x24+8,8)]⟩] u1 u2 at r1
  rw [see] at r1
  obtain ⟨r2,p3⟩ := one_addi e p2 (src := 5) (dst := 5) (by decide +kernel)
    (inst480 u2 (e.controls _ p2.frame).2.1)
    (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ pn 1 rfl
  let w := a.b.number.toBitVec+1
  let u3 := regStep l.actualEntry 480 u2 5 w
  change At (a := a) l u3 482 at p3
  have h3 := h2.regNext p3 (by decide)
  have sp3 : HasWord u3 24 a.b.sprec := sp2.regKeep (by decide)
  have next : HasWord u3 5 w := word_set (validReg _ (by decide)) _
  have wr : canWrite a.b (a.b.sprec+8) 8 := ⟨by decide,g.numberAligned,numberWrite _ _⟩
  obtain ⟨r3,p4⟩ := one_store8 e p3 (base := 24) (src := 5) (by decide +kernel)
    (inst482 u3 (e.controls _ p3.frame).2.2)
    (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide))) _ w (a.b.sprec+8) sp3 next 8 rfl
    rfl wr g.numberAligned
  let u4 := storeStep l.actualEntry 482 u3 (a.physical (a.b.sprec+8)) 8 (w.setWidth (8*8))
  change At (a := a) l u4 486 at p4
  have last : reg u3 .x24 = a.b.sprec := by
    have key : u3.regs.get? .x24 = some a.b.sprec := sp3
    simp [reg,key]
  change Runs a [⟨address l.actualEntry 482,fetchWidth (address l.actualEntry 482) 482,
    [(.write,reg u3 .x24+8,8)]⟩] u3 u4 at r3
  rw [last] at r3
  rw [publishLog,e.located.entry]
  refine ⟨u4,(r0.append (r1.append (r2.append r3))).path,h3.storeNext p4,c.reply.finish g ?_⟩
  rw [committed,if_neg ne,← count]
  exact slot_store (s := u3) (off := 482) (w := w) e ⟨wr,g.writeValid (numberWrite _ _)⟩

end Quic.PacketBuild.RISCV64
