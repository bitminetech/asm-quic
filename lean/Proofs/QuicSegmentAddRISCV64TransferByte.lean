import Proofs.QuicSegmentAddRISCV64Byte
import Proofs.QuicSegmentAddPayload


noncomputable section
namespace Quic.SegmentAdd.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes Heap Block Write readLE)
open Quic.HeapFree.Registered (Event inside returnPC)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.SegmentAdd.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)

set_option maxRecDepth 25000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {load : Load .linuxRV} {s t : RAMMachine}


variable {m : Bytes} {g : Gap} {node i : Nat}

structure CopyAt (a : Invocation) (s : RAMMachine) (off : Nat) (m : Bytes)
    (g : Gap) (node i written : Nat) : Prop where
  active : Live a s off
  state : HasWord s 25 (a.b.state)
  limit : HasWord s 21 (BitVec.ofNat 64 a.x.request.stop)
  link : HasWord s 22 (recordPtr a.b node)
  locals : Locals a s g
  source : HasWord s 20 (readPtr a.b a.x.request g i)
  dest : HasWord s 5 (writePtr a.b node i)
  count : HasWord s 6 (BitVec.ofNat 64 (g.length - i))
  arena : Mirror a.b.extent (view (bytes a s) a.b.state) (part a.x g node (allocatedArena m g) written)

theorem StartCopy.start (c : StartCopy a s m g node) :
    CopyAt a s 168 m g node 0 0 := by
  refine ⟨c.iter.active,c.iter.state,c.iter.limit,c.iter.link,c.locals,?_,?_,c.count,?_⟩
  · simp only [readPtr,BitVec.add_zero]
    exact c.iter.source
  · simp only [writePtr,BitVec.add_zero]
    exact c.dest
  · rw [part_zero];exact c.iter.arena

def transferLog (b : Buffers) (q : Request) (g : Gap) (node i : Nat) : List Event :=
  [⟨b.entry + 168,4,[(.read,readPtr b q g i,1)]⟩,
   ⟨b.entry + 172,4,[(.write,writePtr b node i,1)]⟩]

theorem transferScope (e : Loaded load a) (room : Space a.b a.x.request g node) (lt : i < g.length) :
    Scoped .linuxRV a.b (transferLog a.b a.x.request g node i) := by
  have geo := e.geometry
  have len : (a.b.code .linuxRV).size = 234 := rfl
  refine Scoped.cons (geo.observed (d := 168) (w := 4) (by rw [len];decide) (by decide) (singleAccess (show Allowed .linuxRV a.b (.read,readPtr a.b a.x.request g i,1) from .inr (.inl (room.read e.geometry lt).1)))) ?_
  refine Scoped.cons (geo.observed (d := 172) (w := 4) (by rw [len];decide) (by decide) (singleAccess (show Allowed .linuxRV a.b (.write,writePtr a.b node i,1) from .inr (.inl (room.write e.geometry lt).1)))) ?_
  exact Scoped.empty

theorem transfer (e : Loaded load a) (room : Space a.b a.x.request g node) (lt : i < g.length)
    (c : CopyAt a s 168 m g node i i) :
    ∃ t, Runs a (transferLog a.b a.x.request g node i) s t ∧
      CopyAt a t 176 m g node i (i+1) := by
  have h := c.active
  let src := readPtr a.b a.x.request g i
  let dst := writePtr a.b node i
  let x := a.x.data (a.x.request.source g.start + i)
  have read : inside a.b.source src 1 := (room.read e.geometry lt).1
  have write : inside a.b.arena dst 1 := (room.write e.geometry lt).1
  have sample : bytes a s src.toNat = x :=
    room.byte e.geometry e.input lt h.frame.2
  have val := congrArg UInt8.toBitVec sample
  have p58 : At (a := a) load s 168 := ⟨by rw [←e.entry];exact h.pc,h.frame.1⟩
  have byte : mappedBytes (mapping a s) src 1 = x.toBitVec := by
    simpa [bytes,mappedBytesView,src.isLt] using val
  obtain ⟨r58,p59⟩ := one_load1 e p58 (by decide) (src := 20) (dst := 7) (.inr (validReg _ (by decide))) (validReg _ (by decide)) src
    c.source 0 rfl src (BitVec.add_zero _) ⟨by decide,Nat.mod_one _,.inr (.inl read)⟩ (.inl (by simp [xreg,duringCall,volatileReg,ScratchRegister]))
  rw [byte] at r58 p59
  let u := regStep load.actualEntry 168 s 7 (x.toBitVec.setWidth 64)
  change At (a := a) load u 172 at p59
  have data : HasWord u 7 (x.toBitVec.setWidth 64) := word_set (n := 7) (validReg _ (by decide)) _
  have ptr : HasWord u 5 dst := c.dest.regKeep (by decide)
  obtain ⟨r59,p60⟩ := one_store1 e p59 (by decide) (base := 5) (src := 7)
    (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide))) _ _ _ ptr data 0 rfl (BitVec.add_zero _)
    ⟨by decide,Nat.mod_one _,.inr (.inl write)⟩ (Nat.mod_one _)
  rw [show (x.toBitVec.setWidth 64).setWidth (8*1) = x.toBitVec by simp] at r59 p60
  let t := storeStep load.actualEntry 172 u (a.physical dst) 1 x.toBitVec
  change At (a := a) load t 176 at p60
  obtain ⟨frame,eq⟩ := saveByte (s := u) (t := t) (x := x) (off := 172) e write
    (h.frame.mem p59.frame rfl) p60.frame rfl
  obtain ⟨state,same⟩ := room.put e.geometry lt c.arena eq
  have bank := StackBank e h.bank same
  have fromReg : reg s .x20 = src := by
    have z : s.regs.get? .x20 = some src := c.source
    simp [reg,z]
  have toReg : reg u .x5 = dst := by
    have z : u.regs.get? .x5 = some dst := ptr
    simp [reg,z]
  have run := r58.append r59
  simp only [observe,e.width,List.cons_append,List.nil_append,fromReg,toReg] at run
  refine ⟨t,?_,⟨?_,frame,?_,bank,?_⟩,?_,?_,?_,⟨?_,?_⟩,?_,?_,?_,state⟩
  · unfold transferLog;rw [e.entry];exact run
  · rw [e.entry];exact p60.pc
  · exact (h.stack.regKeep (by decide)).storeKeep
  · exact (h.out.regKeep (by decide)).storeKeep
  · exact (c.state.regKeep (by decide)).storeKeep
  · exact (c.limit.regKeep (by decide)).storeKeep
  · exact (c.link.regKeep (by decide)).storeKeep
  · exact (c.locals.successor.regKeep (by decide)).storeKeep
  · exact (c.locals.stop.regKeep (by decide)).storeKeep
  · exact (c.source.regKeep (by decide)).storeKeep
  · exact (c.dest.regKeep (by decide)).storeKeep
  · exact (c.count.regKeep (by decide)).storeKeep

end Quic.SegmentAdd.RISCV64
