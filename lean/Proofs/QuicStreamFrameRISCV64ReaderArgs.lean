import Proofs.QuicStreamFrameReaderKey
import Proofs.QuicStreamFrameGateProtect
import Expected.QuicStreamFrameRISCV64GateImage
import Proofs.QuicStreamFrameRISCV64ReaderSites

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

variable {fit : representable a.b.q}

def stagedReader (q : Request) (fit : representable q) :=
  (96,arenaWord q)::(88,lengthValue q fit)::(80,q.offset.toBitVec)::sizeSlots q fit

theorem usedSlots (q : Request) (fit : representable q) :
    ∀ x ∈ readerSlots q fit, x ∈ stagedReader q fit := by
  intro x hx
  simp only [readerSlots,List.mem_cons,List.not_mem_nil] at hx
  rcases hx with rfl|rfl|rfl|rfl|rfl|no <;> simp_all [stagedReader,sizeSlots,lengthSlots]

structure BeforeReader (l : Load .linuxRV) (a : Invocation) (fit : representable a.b.q) (t : RAMMachine) : Prop where
  active : Active l a t (callOffset .reader)
  setup : Setup .linuxRV a.b fit (bytes a a.initial) (bytes a t) (saved a.initial) (stagedReader a.b.q fit)
  pair : LengthPair .linuxRV a.b fit (bytes a t)
  arg0 : HasWord t 10 (a.b.stream)
  arg1 : HasWord t 11 (a.b.arena)
  arg2 : HasWord t 12 (localPtr .linuxRV a.b 80)
  arg3 : HasWord t 13 (localPtr .linuxRV a.b 96)
  arg4 : HasWord t 14 (a.b.output)
  count : HasWord t 24 (lengthValue a.b.q fit)
  total : HasWord t 22 (frameSize a.b.q fit)

theorem arenaFirst (g : Geometry .linuxRV a.b) : inside a.b.state a.b.arena 8 :=
  includes (by change 8 ≤ a.b.q.arena;have := g.conn;omega)

def readerArgsLog (b : Buffers) : List Event :=
  [⟨address b.entry 206,fetchWidth (address b.entry 206) 206,[(.read,b.request,8)]⟩,
   ⟨address b.entry 210,fetchWidth (address b.entry 210) 210,[(.write,localPtr .linuxRV b 80,8)]⟩,
   ⟨address b.entry 212,fetchWidth (address b.entry 212) 212,[(.write,localPtr .linuxRV b 88,8)]⟩,
   ⟨address b.entry 214,fetchWidth (address b.entry 214) 214,[(.read,b.arena,8)]⟩,
   ⟨address b.entry 218,fetchWidth (address b.entry 218) 218,[(.write,localPtr .linuxRV b 96,8)]⟩,
   ⟨address b.entry 220,fetchWidth (address b.entry 220) 220,[]⟩,
   ⟨address b.entry 222,fetchWidth (address b.entry 222) 222,[]⟩,
   ⟨address b.entry 224,fetchWidth (address b.entry 224) 224,[]⟩,
   ⟨address b.entry 226,fetchWidth (address b.entry 226) 226,[]⟩,
   ⟨address b.entry 228,fetchWidth (address b.entry 228) 228,[]⟩]

theorem readerArgsScope (e : Loaded l a) : Scoped .linuxRV a.b (readerArgsLog a.b) := by
  have g := e.geometry
  have fw (j : Nat) : 0 < fetchWidth (address a.b.entry j) j ∧ fetchWidth (address a.b.entry j) j ≤ 4 := by
    unfold fetchWidth
    split <;> decide
  refine Scoped.cons (g.observed (d := 206)
    (by change 206 + _ ≤ 424;have := (fw 206).2;omega) (fw 206).1 (singleAccess
      (x := (.read,a.b.request,8)) (show reads .linuxRV a.b a.b.request 8 from
        .inr (.inr (.inl g.firstArg))))) ?_
  refine Scoped.cons (g.observed (d := 210)
    (by change 210 + _ ≤ 424;have := (fw 210).2;omega) (fw 210).1 (singleAccess
      (x := (.write,localPtr .linuxRV a.b 80,8)) (show writes .linuxRV a.b (localPtr .linuxRV a.b 80) 8 from
        localWrite g (by decide) (by decide)))) ?_
  refine Scoped.cons (g.observed (d := 212)
    (by change 212 + _ ≤ 424;have := (fw 212).2;omega) (fw 212).1 (singleAccess
      (x := (.write,localPtr .linuxRV a.b 88,8)) (show writes .linuxRV a.b (localPtr .linuxRV a.b 88) 8 from
        localWrite g (by decide) (by decide)))) ?_
  refine Scoped.cons (g.observed (d := 214)
    (by change 214 + _ ≤ 424;have := (fw 214).2;omega) (fw 214).1 (singleAccess
      (x := (.read,a.b.arena,8)) (show reads .linuxRV a.b a.b.arena 8 from
        .inl (arenaFirst g)))) ?_
  refine Scoped.cons (g.observed (d := 218)
    (by change 218 + _ ≤ 424;have := (fw 218).2;omega) (fw 218).1 (singleAccess
      (x := (.write,localPtr .linuxRV a.b 96,8)) (show writes .linuxRV a.b (localPtr .linuxRV a.b 96) 8 from
        localWrite g (by decide) (by decide)))) ?_
  refine Scoped.cons (g.observed (d := 220)
    (by change 220 + _ ≤ 424;have := (fw 220).2;omega) (fw 220).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 222)
    (by change 222 + _ ≤ 424;have := (fw 222).2;omega) (fw 222).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 224)
    (by change 224 + _ ≤ 424;have := (fw 224).2;omega) (fw 224).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 226)
    (by change 226 + _ ≤ 424;have := (fw 226).2;omega) (fw 226).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 228)
    (by change 228 + _ ≤ 424;have := (fw 228).2;omega) (fw 228).1 noAccess) ?_
  exact .empty

theorem readerArgs (e : Loaded l a) (h : SizedFrame l a fit s) :
    ∃ t, Path engine .linuxRV a.b (readerArgsLog a.b) s t ∧ BeforeReader l a fit t := by
  have g := e.geometry
  have act := h.active
  have access0 : canRead a.b a.b.request 8 :=
    ⟨by decide,g.aligned _ (by simp),.inr (.inr (.inl g.firstArg))⟩
  obtain ⟨r0,p1⟩ := one_load8 e act.pc (src := 20) (dst := 5) (by decide +kernel)
    (inst206 s (e.controls _ act.pc.frame).2.2) (.inr (validReg _ (by decide)))
    (validReg _ (by decide)) _ act.request 0 rfl a.b.request (BitVec.add_zero _) access0
    (.inl (by simp [duringCall,xreg,volatileReg,ScratchRegister]))
  have val0 : mappedBytes (mapping a s) a.b.request 8 = a.b.q.offset.toBitVec :=
    (mappedWord (subvalid g.args g.firstArg) rfl).trans
      (h.setup.bank.offset_eq g e.fields (fun _ ok => mappedWord ok rfl))
  rw [val0] at r0 p1
  let s1 := regStep l.actualEntry 206 s 5 (a.b.q.offset.toBitVec)
  change At (origin := s) (a := a) l s1 210 at p1
  have a1 : Active l a s1 210 := act.regNext p1 (by decide)
  have path0 := r0.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 206,
    fetchWidth (address l.actualEntry 206) 206,[(.read,reg s .x20,8)]⟩] s s1 at path0
  have ptr0 : reg s .x20 = a.b.request := by
    have w : s.regs.get? .x20 = some a.b.request := act.request
    simp [reg,w]
  rw [ptr0] at path0
  have x5at1 : HasWord s1 5 (a.b.q.offset.toBitVec) := word_set (validReg _ (by decide)) _
  have x22at1 : HasWord s1 22 (frameSize a.b.q fit) := h.total.regKeep (by decide)
  have x24at1 : HasWord s1 24 (lengthValue a.b.q fit) := h.count.regKeep (by decide)
  have slot1 := wordSlot g (d := 192) (by decide) (by decide)
  obtain ⟨r1,p2⟩ := one_store8 e p1 (base := 2) (src := 5) (by decide +kernel)
    (inst210 s1 (e.controls _ p1.frame).2.1) (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide)))
    _ (a.b.q.offset.toBitVec) (cell .linuxRV a.b 192) a1.sp x5at1 192 rfl rfl slot1.1 slot1.1.2.1
  let s2 := storeStep l.actualEntry 210 s1 (a.physical (cell .linuxRV a.b 192)) 8
    ((a.b.q.offset.toBitVec).setWidth (8*8))
  change At (a := a) l s2 212 s at p2
  have path1 := r1.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 210,
    fetchWidth (address l.actualEntry 210) 210,[(.write,reg s1 .x2+192,8)]⟩] s1 s2 at path1
  rw [reg2 a1.sp] at path1
  have mem1 := slot_store (off := 210) (w := a.b.q.offset.toBitVec) (s := s1) e slot1
  have b2 := h.setup.add (i := 80) g (by decide) (by simp [sizeSlots,lengthSlots] <;> decide) mem1
  have l2 := h.pair.store (i := 80) g (by decide) mem1
  have a2 : Active l a s2 212 :=
    ⟨p2.reset,b2.original,a1.sp.storeKeep,a1.arena.storeKeep,a1.stream.storeKeep,
      a1.request.storeKeep,a1.packet.storeKeep,a1.output.storeKeep,a1.report.storeKeep⟩
  have x22at2 : HasWord s2 22 (frameSize a.b.q fit) := x22at1.storeKeep
  have x24at2 : HasWord s2 24 (lengthValue a.b.q fit) := x24at1.storeKeep
  have slot2 := wordSlot g (d := 200) (by decide) (by decide)
  obtain ⟨r2,p3⟩ := one_store8 e p2 (base := 2) (src := 24) (by decide +kernel)
    (inst212 s2 (e.controls _ p2.frame).2.1) (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide)))
    _ (lengthValue a.b.q fit) (cell .linuxRV a.b 200) a2.sp x24at2 200 rfl rfl slot2.1 slot2.1.2.1
  let s3 := storeStep l.actualEntry 212 s2 (a.physical (cell .linuxRV a.b 200)) 8
    ((lengthValue a.b.q fit).setWidth (8*8))
  change At (a := a) l s3 214 s at p3
  have path2 := r2.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 212,
    fetchWidth (address l.actualEntry 212) 212,[(.write,reg s2 .x2+200,8)]⟩] s2 s3 at path2
  rw [reg2 a2.sp] at path2
  have mem2 := slot_store (off := 212) (w := lengthValue a.b.q fit) (s := s2) e slot2
  have b3 := b2.add (i := 88) g (by decide) (by simp [sizeSlots,lengthSlots] <;> decide) mem2
  have l3 := l2.store (i := 88) g (by decide) mem2
  have a3 : Active l a s3 214 :=
    ⟨p3.reset,b3.original,a2.sp.storeKeep,a2.arena.storeKeep,a2.stream.storeKeep,
      a2.request.storeKeep,a2.packet.storeKeep,a2.output.storeKeep,a2.report.storeKeep⟩
  have x22at3 : HasWord s3 22 (frameSize a.b.q fit) := x22at2.storeKeep
  have x24at3 : HasWord s3 24 (lengthValue a.b.q fit) := x24at2.storeKeep
  have access3 : canRead a.b a.b.arena 8 :=
    ⟨by decide,g.aligned _ (by simp),.inl (arenaFirst g)⟩
  obtain ⟨r3,p4⟩ := one_load8 e p3 (src := 25) (dst := 5) (by decide +kernel)
    (inst214 s3 (e.controls _ p3.frame).2.2) (.inr (validReg _ (by decide)))
    (validReg _ (by decide)) _ a3.arena 0 rfl a.b.arena (BitVec.add_zero _) access3
    (.inl (by simp [duringCall,xreg,volatileReg,ScratchRegister]))
  have val3 : mappedBytes (mapping a s3) a.b.arena 8 = arenaWord a.b.q :=
    (mappedWord (subvalid g.state (arenaFirst g)) rfl).trans
      (b3.bank.arenaWord_eq g e.fields (fun _ ok => mappedWord ok rfl))
  rw [val3] at r3 p4
  let s4 := regStep l.actualEntry 214 s3 5 (arenaWord a.b.q)
  change At (origin := s) (a := a) l s4 218 at p4
  have a4 : Active l a s4 218 := a3.regNext p4 (by decide)
  have path3 := r3.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 214,
    fetchWidth (address l.actualEntry 214) 214,[(.read,reg s3 .x25,8)]⟩] s3 s4 at path3
  have ptr3 : reg s3 .x25 = a.b.arena := by
    have w : s3.regs.get? .x25 = some a.b.arena := a3.arena
    simp [reg,w]
  rw [ptr3] at path3
  have x5at4 : HasWord s4 5 (arenaWord a.b.q) := word_set (validReg _ (by decide)) _
  have x22at4 : HasWord s4 22 (frameSize a.b.q fit) := x22at3.regKeep (by decide)
  have x24at4 : HasWord s4 24 (lengthValue a.b.q fit) := x24at3.regKeep (by decide)
  have slot4 := wordSlot g (d := 208) (by decide) (by decide)
  obtain ⟨r4,p5⟩ := one_store8 e p4 (base := 2) (src := 5) (by decide +kernel)
    (inst218 s4 (e.controls _ p4.frame).2.1) (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide)))
    _ (arenaWord a.b.q) (cell .linuxRV a.b 208) a4.sp x5at4 208 rfl rfl slot4.1 slot4.1.2.1
  let s5 := storeStep l.actualEntry 218 s4 (a.physical (cell .linuxRV a.b 208)) 8
    ((arenaWord a.b.q).setWidth (8*8))
  change At (a := a) l s5 220 s at p5
  have path4 := r4.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 218,
    fetchWidth (address l.actualEntry 218) 218,[(.write,reg s4 .x2+208,8)]⟩] s4 s5 at path4
  rw [reg2 a4.sp] at path4
  have mem4 := slot_store (off := 218) (w := arenaWord a.b.q) (s := s4) e slot4
  have b5 := b3.add (i := 96) g (by decide) (by simp [sizeSlots,lengthSlots] <;> decide) mem4
  have l5 := l3.store (i := 96) g (by decide) mem4
  have a5 : Active l a s5 220 :=
    ⟨p5.reset,b5.original,a4.sp.storeKeep,a4.arena.storeKeep,a4.stream.storeKeep,
      a4.request.storeKeep,a4.packet.storeKeep,a4.output.storeKeep,a4.report.storeKeep⟩
  have x22at5 : HasWord s5 22 (frameSize a.b.q fit) := x22at4.storeKeep
  have x24at5 : HasWord s5 24 (lengthValue a.b.q fit) := x24at4.storeKeep
  obtain ⟨r5,p6⟩ := one_add e p5 (lhs := 0) (rhs := 18) (dst := 10) (by decide +kernel)
    (inst220 s5 (e.controls _ p5.frame).2.1) (.inl rfl) (.inr (validReg _ (by decide)))
    (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) 0 _ rfl a5.stream rfl
  rw [show (0 : Address)+a.b.stream = a.b.stream by simp] at r5 p6
  let s6 := regStep l.actualEntry 220 s5 10 (a.b.stream)
  change At (origin := s) (a := a) l s6 222 at p6
  have a6 : Active l a s6 222 := a5.regNext p6 (by decide)
  have x10at6 : HasWord s6 10 (a.b.stream) := word_set (validReg _ (by decide)) _
  have x22at6 : HasWord s6 22 (frameSize a.b.q fit) := x22at5.regKeep (by decide)
  have x24at6 : HasWord s6 24 (lengthValue a.b.q fit) := x24at5.regKeep (by decide)
  obtain ⟨r6,p7⟩ := one_add e p6 (lhs := 0) (rhs := 25) (dst := 11) (by decide +kernel)
    (inst222 s6 (e.controls _ p6.frame).2.1) (.inl rfl) (.inr (validReg _ (by decide)))
    (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) 0 _ rfl a6.arena rfl
  rw [show (0 : Address)+a.b.arena = a.b.arena by simp] at r6 p7
  let s7 := regStep l.actualEntry 222 s6 11 (a.b.arena)
  change At (origin := s) (a := a) l s7 224 at p7
  have a7 : Active l a s7 224 := a6.regNext p7 (by decide)
  have x10at7 : HasWord s7 10 (a.b.stream) := x10at6.regKeep (by decide)
  have x11at7 : HasWord s7 11 (a.b.arena) := word_set (validReg _ (by decide)) _
  have x22at7 : HasWord s7 22 (frameSize a.b.q fit) := x22at6.regKeep (by decide)
  have x24at7 : HasWord s7 24 (lengthValue a.b.q fit) := x24at6.regKeep (by decide)
  obtain ⟨r7,p8⟩ := one_addi e p7 (src := 2) (dst := 12) (by decide +kernel)
    (inst224 s7 (e.controls _ p7.frame).2.1) (.inr (validReg _ (by decide)))
    (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister])
    _ a7.sp 192 rfl
  let s8 := regStep l.actualEntry 224 s7 12 (localPtr .linuxRV a.b 80)
  change At (origin := s) (a := a) l s8 226 at p8
  have a8 : Active l a s8 226 := a7.regNext p8 (by decide)
  have x10at8 : HasWord s8 10 (a.b.stream) := x10at7.regKeep (by decide)
  have x11at8 : HasWord s8 11 (a.b.arena) := x11at7.regKeep (by decide)
  have x12at8 : HasWord s8 12 (localPtr .linuxRV a.b 80) := word_set (validReg _ (by decide)) _
  have x22at8 : HasWord s8 22 (frameSize a.b.q fit) := x22at7.regKeep (by decide)
  have x24at8 : HasWord s8 24 (lengthValue a.b.q fit) := x24at7.regKeep (by decide)
  obtain ⟨r8,p9⟩ := one_addi e p8 (src := 2) (dst := 13) (by decide +kernel)
    (inst226 s8 (e.controls _ p8.frame).2.1) (.inr (validReg _ (by decide)))
    (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister])
    _ a8.sp 208 rfl
  let s9 := regStep l.actualEntry 226 s8 13 (localPtr .linuxRV a.b 96)
  change At (origin := s) (a := a) l s9 228 at p9
  have a9 : Active l a s9 228 := a8.regNext p9 (by decide)
  have x10at9 : HasWord s9 10 (a.b.stream) := x10at8.regKeep (by decide)
  have x11at9 : HasWord s9 11 (a.b.arena) := x11at8.regKeep (by decide)
  have x12at9 : HasWord s9 12 (localPtr .linuxRV a.b 80) := x12at8.regKeep (by decide)
  have x13at9 : HasWord s9 13 (localPtr .linuxRV a.b 96) := word_set (validReg _ (by decide)) _
  have x22at9 : HasWord s9 22 (frameSize a.b.q fit) := x22at8.regKeep (by decide)
  have x24at9 : HasWord s9 24 (lengthValue a.b.q fit) := x24at8.regKeep (by decide)
  obtain ⟨r9,p10⟩ := one_add e p9 (lhs := 0) (rhs := 19) (dst := 14) (by decide +kernel)
    (inst228 s9 (e.controls _ p9.frame).2.1) (.inl rfl) (.inr (validReg _ (by decide)))
    (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) 0 _ rfl a9.output rfl
  rw [show (0 : Address)+a.b.output = a.b.output by simp] at r9 p10
  let s10 := regStep l.actualEntry 228 s9 14 (a.b.output)
  change At (origin := s) (a := a) l s10 230 at p10
  have a10 : Active l a s10 230 := a9.regNext p10 (by decide)
  have x10at10 : HasWord s10 10 (a.b.stream) := x10at9.regKeep (by decide)
  have x11at10 : HasWord s10 11 (a.b.arena) := x11at9.regKeep (by decide)
  have x12at10 : HasWord s10 12 (localPtr .linuxRV a.b 80) := x12at9.regKeep (by decide)
  have x13at10 : HasWord s10 13 (localPtr .linuxRV a.b 96) := x13at9.regKeep (by decide)
  have x14at10 : HasWord s10 14 (a.b.output) := word_set (validReg _ (by decide)) _
  have x22at10 : HasWord s10 22 (frameSize a.b.q fit) := x22at9.regKeep (by decide)
  have x24at10 : HasWord s10 24 (lengthValue a.b.q fit) := x24at9.regKeep (by decide)
  rw [readerArgsLog,e.located.entry]
  exact ⟨s10,path0.append (path1.append (path2.append (path3.append (path4.append (r5.path.append (r6.path.append (r7.path.append (r8.path.append (r9.path))))))))),
    a10,b5,l5,x10at10,x11at10,x12at10,x13at10,x14at10,x24at10,x22at10⟩

end Quic.StreamFrame.RISCV64
