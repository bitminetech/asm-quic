import Proofs.QuicStreamFrameSetup
import Proofs.QuicStreamFrameGateProtect
import Expected.QuicStreamFrameRISCV64GateImage
import Proofs.QuicStreamFrameRISCV64LengthSites

noncomputable section
namespace Quic.StreamFrame.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.StreamFrame.Registered
open Quic.StreamFree.Registered (wordAt written submem subvalid)
open Quic.HeapAlloc.Registered (offset_nat)

set_option maxRecDepth 50000
set_option maxHeartbeats 7000000

variable {l : Load .linuxRV} {a : Invocation} {s : RAMMachine}

open Quic.RISCV64.WordRAM
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_in)
open Quic.StreamFree.Registered (subvalid subinside submem)
variable {ring : Load .linuxRV}

open Quic.Put24.Contract (Profile)
variable {fit : representable a.b.q}

def sizeSlots (q : Request) (fit : representable q) :=
  lengthSlots q fit

structure BeforeLength (l : Load .linuxRV) (a : Invocation) (fit : representable a.b.q) (t : RAMMachine) : Prop where
  active : Active l a t (callOffset .dataSize)
  setup : Setup .linuxRV a.b fit (bytes a a.initial) (bytes a t) (saved a.initial) (sizeSlots a.b.q fit)
  arg : HasWord t 10 (localPtr .linuxRV a.b 40)
  out : HasWord t 11 (localPtr .linuxRV a.b 48)
  count : HasWord t 24 (lengthValue a.b.q fit)
  total : HasWord t 22 (frameSize a.b.q fit)

def stageSizeLog (b : Buffers) : List Event :=
  [⟨address b.entry 182,fetchWidth (address b.entry 182) 182,[(.write,localPtr .linuxRV b 56,8)]⟩,
   ⟨address b.entry 184,fetchWidth (address b.entry 184) 184,[(.write,localPtr .linuxRV b 40,8)]⟩,
   ⟨address b.entry 186,fetchWidth (address b.entry 186) 186,[]⟩,
   ⟨address b.entry 188,fetchWidth (address b.entry 188) 188,[]⟩,
   ⟨address b.entry 192,fetchWidth (address b.entry 192) 192,[]⟩,
   ⟨address b.entry 194,fetchWidth (address b.entry 194) 194,[(.write,localPtr .linuxRV b 104,8)]⟩,
   ⟨address b.entry 196,fetchWidth (address b.entry 196) 196,[(.write,localPtr .linuxRV b 112,8)]⟩,
   ⟨address b.entry 198,fetchWidth (address b.entry 198) 198,[]⟩,
   ⟨address b.entry 200,fetchWidth (address b.entry 200) 200,[]⟩]

theorem stageSizeScope (e : Loaded l a) : Scoped .linuxRV a.b (stageSizeLog a.b) := by
  have g := e.geometry
  have fw (j : Nat) : 0 < fetchWidth (address a.b.entry j) j ∧ fetchWidth (address a.b.entry j) j ≤ 4 := by
    unfold fetchWidth
    split <;> decide
  refine Scoped.cons (g.observed (d := 182)
    (by change 182 + _ ≤ 424;have := (fw 182).2;omega) (fw 182).1 (singleAccess
      (x := (.write,localPtr .linuxRV a.b 56,8)) (show writes .linuxRV a.b (localPtr .linuxRV a.b 56) 8 from
        localWrite g (by decide) (by decide)))) ?_
  refine Scoped.cons (g.observed (d := 184)
    (by change 184 + _ ≤ 424;have := (fw 184).2;omega) (fw 184).1 (singleAccess
      (x := (.write,localPtr .linuxRV a.b 40,8)) (show writes .linuxRV a.b (localPtr .linuxRV a.b 40) 8 from
        localWrite g (by decide) (by decide)))) ?_
  refine Scoped.cons (g.observed (d := 186)
    (by change 186 + _ ≤ 424;have := (fw 186).2;omega) (fw 186).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 188)
    (by change 188 + _ ≤ 424;have := (fw 188).2;omega) (fw 188).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 192)
    (by change 192 + _ ≤ 424;have := (fw 192).2;omega) (fw 192).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 194)
    (by change 194 + _ ≤ 424;have := (fw 194).2;omega) (fw 194).1 (singleAccess
      (x := (.write,localPtr .linuxRV a.b 104,8)) (show writes .linuxRV a.b (localPtr .linuxRV a.b 104) 8 from
        localWrite g (by decide) (by decide)))) ?_
  refine Scoped.cons (g.observed (d := 196)
    (by change 196 + _ ≤ 424;have := (fw 196).2;omega) (fw 196).1 (singleAccess
      (x := (.write,localPtr .linuxRV a.b 112,8)) (show writes .linuxRV a.b (localPtr .linuxRV a.b 112) 8 from
        localWrite g (by decide) (by decide)))) ?_
  refine Scoped.cons (g.observed (d := 198)
    (by change 198 + _ ≤ 424;have := (fw 198).2;omega) (fw 198).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 200)
    (by change 200 + _ ≤ 424;have := (fw 200).2;omega) (fw 200).1 noAccess) ?_
  exact .empty

theorem stageSize (e : Loaded l a) (offer : Offer l a fit s 182
    (plan a.b.q fit).count (plan a.b.q fit).fin)
    (id : Encoded .linuxRV a.b fit .streamID (bytes a s))
    (offset : Encoded .linuxRV a.b fit .streamOffset (bytes a s)) :
    ∃ t, Path engine .linuxRV a.b (stageSizeLog a.b) s t ∧ BeforeLength l a fit t := by
  have g := e.geometry
  have h := offer.active
  have b0 : Setup .linuxRV a.b fit (bytes a a.initial) (bytes a s) (saved a.initial) [] :=
    ⟨h.bank,savedOutside a.initial,id,offset⟩
  have slot0 := wordSlot g (d := 168) (by decide) (by decide)
  obtain ⟨r0,p1⟩ := one_store8 e h.pc (base := 2) (src := 28) (by decide +kernel)
    (inst182 s (e.controls _ h.pc.frame).2.1) (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide)))
    _ (finWord (plan a.b.q fit).fin) (cell .linuxRV a.b 168) h.sp offer.flag 168 rfl rfl slot0.1 slot0.1.2.1
  let s1 := storeStep l.actualEntry 182 s (a.physical (cell .linuxRV a.b 168)) 8
    ((finWord (plan a.b.q fit).fin).setWidth (8*8))
  change At (a := a) l s1 184 s at p1
  have path0 := r0.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 182,
    fetchWidth (address l.actualEntry 182) 182,[(.write,reg s .x2+168,8)]⟩] s s1 at path0
  rw [reg2 h.sp] at path0
  have mem0 := slot_store (off := 182) (w := finWord (plan a.b.q fit).fin) (s := s) e slot0
  have b1 := b0.add (i := 56) g (by decide) (by simp) mem0
  have a1 : Active l a s1 184 :=
    ⟨p1.reset,b1.original,h.sp.storeKeep,h.arena.storeKeep,h.stream.storeKeep,
      h.request.storeKeep,h.packet.storeKeep,h.output.storeKeep,h.report.storeKeep⟩
  have x5at1 : HasWord s1 5 (roomWord a.b.q) := offer.room.storeKeep
  have x6at1 : HasWord s1 6 (startWord a.b.q) := offer.start.storeKeep
  have x22at1 : HasWord s1 22 (headerWord a.b.q fit) := offer.header.storeKeep
  have x24at1 : HasWord s1 24 (lengthValue a.b.q fit) := offer.count.storeKeep
  have slot1 := wordSlot g (d := 152) (by decide) (by decide)
  obtain ⟨r1,p2⟩ := one_store8 e p1 (base := 2) (src := 24) (by decide +kernel)
    (inst184 s1 (e.controls _ p1.frame).2.1) (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide)))
    _ (lengthValue a.b.q fit) (cell .linuxRV a.b 152) a1.sp x24at1 152 rfl rfl slot1.1 slot1.1.2.1
  let s2 := storeStep l.actualEntry 184 s1 (a.physical (cell .linuxRV a.b 152)) 8
    ((lengthValue a.b.q fit).setWidth (8*8))
  change At (a := a) l s2 186 s at p2
  have path1 := r1.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 184,
    fetchWidth (address l.actualEntry 184) 184,[(.write,reg s1 .x2+152,8)]⟩] s1 s2 at path1
  rw [reg2 a1.sp] at path1
  have mem1 := slot_store (off := 184) (w := lengthValue a.b.q fit) (s := s1) e slot1
  have b2 := b1.add (i := 40) g (by decide) (by simp <;> decide) mem1
  have a2 : Active l a s2 186 :=
    ⟨p2.reset,b2.original,a1.sp.storeKeep,a1.arena.storeKeep,a1.stream.storeKeep,
      a1.request.storeKeep,a1.packet.storeKeep,a1.output.storeKeep,a1.report.storeKeep⟩
  have x5at2 : HasWord s2 5 (roomWord a.b.q) := x5at1.storeKeep
  have x6at2 : HasWord s2 6 (startWord a.b.q) := x6at1.storeKeep
  have x22at2 : HasWord s2 22 (headerWord a.b.q fit) := x22at1.storeKeep
  have x24at2 : HasWord s2 24 (lengthValue a.b.q fit) := x24at1.storeKeep
  obtain ⟨r2,p3⟩ := one_add e p2 (lhs := 5) (rhs := 6) (dst := 5) (by decide +kernel)
    (inst186 s2 (e.controls _ p2.frame).2.1) (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide)))
    (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister])
    _ _ x5at2 x6at2 rfl
  let s3 := regStep l.actualEntry 186 s2 5 (payloadEnd a.b.q)
  change At (origin := s) (a := a) l s3 188 at p3
  have a3 : Active l a s3 188 := a2.regNext p3 (by decide)
  have x5at3 : HasWord s3 5 (payloadEnd a.b.q) := word_set (validReg _ (by decide)) _
  have x6at3 : HasWord s3 6 (startWord a.b.q) := x6at2.regKeep (by decide)
  have x22at3 : HasWord s3 22 (headerWord a.b.q fit) := x22at2.regKeep (by decide)
  have x24at3 : HasWord s3 24 (lengthValue a.b.q fit) := x24at2.regKeep (by decide)
  obtain ⟨r3,p4⟩ := one_add e p3 (lhs := 22) (rhs := 6) (dst := 7) (by decide +kernel)
    (inst188 s3 (e.controls _ p3.frame).2.2) (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide)))
    (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister])
    _ _ x22at3 x6at3 rfl
  let s4 := regStep l.actualEntry 188 s3 7 (payloadStart a.b.q fit)
  change At (origin := s) (a := a) l s4 192 at p4
  have a4 : Active l a s4 192 := a3.regNext p4 (by decide)
  have x5at4 : HasWord s4 5 (payloadEnd a.b.q) := x5at3.regKeep (by decide)
  have x7at4 : HasWord s4 7 (payloadStart a.b.q fit) := word_set (validReg _ (by decide)) _
  have x22at4 : HasWord s4 22 (headerWord a.b.q fit) := x22at3.regKeep (by decide)
  have x24at4 : HasWord s4 24 (lengthValue a.b.q fit) := x24at3.regKeep (by decide)
  obtain ⟨r4,p5⟩ := one_add e p4 (lhs := 22) (rhs := 24) (dst := 22) (by decide +kernel)
    (inst192 s4 (e.controls _ p4.frame).2.1) (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide)))
    (validReg _ (by decide)) (by simp [xreg,duringCall])
    _ _ x22at4 x24at4 rfl
  let s5 := regStep l.actualEntry 192 s4 22 (frameSize a.b.q fit)
  change At (origin := s) (a := a) l s5 194 at p5
  have a5 : Active l a s5 194 := a4.savedNext p5 (.inl rfl)
  have x5at5 : HasWord s5 5 (payloadEnd a.b.q) := x5at4.regKeep (by decide)
  have x7at5 : HasWord s5 7 (payloadStart a.b.q fit) := x7at4.regKeep (by decide)
  have x22at5 : HasWord s5 22 (frameSize a.b.q fit) := word_set (validReg _ (by decide)) _
  have x24at5 : HasWord s5 24 (lengthValue a.b.q fit) := x24at4.regKeep (by decide)
  have slot5 := wordSlot g (d := 216) (by decide) (by decide)
  obtain ⟨r5,p6⟩ := one_store8 e p5 (base := 2) (src := 5) (by decide +kernel)
    (inst194 s5 (e.controls _ p5.frame).2.1) (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide)))
    _ (payloadEnd a.b.q) (cell .linuxRV a.b 216) a5.sp x5at5 216 rfl rfl slot5.1 slot5.1.2.1
  let s6 := storeStep l.actualEntry 194 s5 (a.physical (cell .linuxRV a.b 216)) 8
    ((payloadEnd a.b.q).setWidth (8*8))
  change At (a := a) l s6 196 s at p6
  have path5 := r5.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 194,
    fetchWidth (address l.actualEntry 194) 194,[(.write,reg s5 .x2+216,8)]⟩] s5 s6 at path5
  rw [reg2 a5.sp] at path5
  have mem5 := slot_store (off := 194) (w := payloadEnd a.b.q) (s := s5) e slot5
  have b6 := b2.add (i := 104) g (by decide) (by simp <;> decide) mem5
  have a6 : Active l a s6 196 :=
    ⟨p6.reset,b6.original,a5.sp.storeKeep,a5.arena.storeKeep,a5.stream.storeKeep,
      a5.request.storeKeep,a5.packet.storeKeep,a5.output.storeKeep,a5.report.storeKeep⟩
  have x7at6 : HasWord s6 7 (payloadStart a.b.q fit) := x7at5.storeKeep
  have x22at6 : HasWord s6 22 (frameSize a.b.q fit) := x22at5.storeKeep
  have x24at6 : HasWord s6 24 (lengthValue a.b.q fit) := x24at5.storeKeep
  have slot6 := wordSlot g (d := 224) (by decide) (by decide)
  obtain ⟨r6,p7⟩ := one_store8 e p6 (base := 2) (src := 7) (by decide +kernel)
    (inst196 s6 (e.controls _ p6.frame).2.1) (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide)))
    _ (payloadStart a.b.q fit) (cell .linuxRV a.b 224) a6.sp x7at6 224 rfl rfl slot6.1 slot6.1.2.1
  let s7 := storeStep l.actualEntry 196 s6 (a.physical (cell .linuxRV a.b 224)) 8
    ((payloadStart a.b.q fit).setWidth (8*8))
  change At (a := a) l s7 198 s at p7
  have path6 := r6.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 196,
    fetchWidth (address l.actualEntry 196) 196,[(.write,reg s6 .x2+224,8)]⟩] s6 s7 at path6
  rw [reg2 a6.sp] at path6
  have mem6 := slot_store (off := 196) (w := payloadStart a.b.q fit) (s := s6) e slot6
  have b7 := b6.add (i := 112) g (by decide) (by simp <;> decide) mem6
  have a7 : Active l a s7 198 :=
    ⟨p7.reset,b7.original,a6.sp.storeKeep,a6.arena.storeKeep,a6.stream.storeKeep,
      a6.request.storeKeep,a6.packet.storeKeep,a6.output.storeKeep,a6.report.storeKeep⟩
  have x22at7 : HasWord s7 22 (frameSize a.b.q fit) := x22at6.storeKeep
  have x24at7 : HasWord s7 24 (lengthValue a.b.q fit) := x24at6.storeKeep
  obtain ⟨r7,p8⟩ := one_addi e p7 (src := 2) (dst := 10) (by decide +kernel)
    (inst198 s7 (e.controls _ p7.frame).2.1) (.inr (validReg _ (by decide)))
    (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister])
    _ a7.sp 152 rfl
  let s8 := regStep l.actualEntry 198 s7 10 (localPtr .linuxRV a.b 40)
  change At (origin := s) (a := a) l s8 200 at p8
  have a8 : Active l a s8 200 := a7.regNext p8 (by decide)
  have x10at8 : HasWord s8 10 (localPtr .linuxRV a.b 40) := word_set (validReg _ (by decide)) _
  have x22at8 : HasWord s8 22 (frameSize a.b.q fit) := x22at7.regKeep (by decide)
  have x24at8 : HasWord s8 24 (lengthValue a.b.q fit) := x24at7.regKeep (by decide)
  obtain ⟨r8,p9⟩ := one_addi e p8 (src := 2) (dst := 11) (by decide +kernel)
    (inst200 s8 (e.controls _ p8.frame).2.1) (.inr (validReg _ (by decide)))
    (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister])
    _ a8.sp 160 rfl
  let s9 := regStep l.actualEntry 200 s8 11 (localPtr .linuxRV a.b 48)
  change At (origin := s) (a := a) l s9 202 at p9
  have a9 : Active l a s9 202 := a8.regNext p9 (by decide)
  have x10at9 : HasWord s9 10 (localPtr .linuxRV a.b 40) := x10at8.regKeep (by decide)
  have x11at9 : HasWord s9 11 (localPtr .linuxRV a.b 48) := word_set (validReg _ (by decide)) _
  have x22at9 : HasWord s9 22 (frameSize a.b.q fit) := x22at8.regKeep (by decide)
  have x24at9 : HasWord s9 24 (lengthValue a.b.q fit) := x24at8.regKeep (by decide)
  rw [stageSizeLog,e.located.entry]
  exact ⟨s9,path0.append (path1.append (r2.path.append (r3.path.append (r4.path.append (path5.append (path6.append (r7.path.append (r8.path)))))))),
    a9,b7,x10at9,x11at9,x24at9,x22at9⟩

end Quic.StreamFrame.RISCV64
