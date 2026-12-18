import Proofs.QuicPeerStreamRISCV64StageArgs

noncomputable section
namespace Quic.PeerStream.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes Heap Block Write readLE)
open Quic.HeapFree.Registered (Event inside returnPC)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.PeerStream.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)

set_option maxRecDepth 25000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {load : Load .linuxRV} {s t : RAMMachine}

variable {m : Bytes} {k : Nat}

structure Creating (a : Invocation) (m : Bytes) (k : Nat) (s : RAMMachine) : Prop where
  frame : Framed a s
  view : View (buffers a) (bytes a s) m
  spill : Spill (saveBase (buffers a)) (saved a) (bytes a s)
  sp : HasWord s 2 (a.b.childSP .linuxRV)
  state : HasWord s 22 (a.b.state)
  output : HasWord s 21 (a.b.output)
  conn : HasWord s 9 (a.b.state + BitVec.ofNat 64 a.input.layout.base.conn + 2040)
  owner : wordAt (bytes a s) ((buffers a).localBase .linuxRV) = BitVec.ofNat 64 a.input.layout.base.conn
  pc : s.regs.get? .PC = some a.b.create
  link : s.regs.get? .x1 = some (a.b.createRet .linuxRV)
  arg : HasWord s 10 (a.b.state)
  request : HasWord s 11 (a.b.localBase .linuxRV)
  bit : HasWord s 18 (BitVec.ofNat 64 (initiator a.input))
  limit : HasWord s 19 (BitVec.ofNat 64 (ordinal a.input))
  current : HasWord s 20 (BitVec.ofNat 64 k)
  prepared : Prepared .linuxRV a.input k (bytes a s)

theorem create_link (e : Loaded load a) :
    a.b.createRet .linuxRV = a.calls.create.actualCall + 4 := by
  rw [createCall e.located e.link e.incoming.1,createResume]
  rfl

theorem create_offset (a : Invocation) :
    a.b.createRet .linuxRV = a.b.entry + BitVec.ofNat 64 152 := by
  rfl

def invokeLog (p : Buffers) : List Event :=
  [⟨p.entry + 144, 4, []⟩,
   ⟨p.entry + 146, 2, []⟩,
   ⟨p.entry + 148, 4, []⟩]

theorem invoke (e : Loaded load a) (c : Staged a m k s) :
    ∃ t, Runs a (invokeLog (buffers a)) s t ∧ Creating a m k t := by
  have p53 := c.atPC e (off := 144) c.pc
  have r53 := one_add e p53 (by decide) (lhs := 0) (rhs := 22) (dst := 10)
    (.inl rfl) (.inr (validReg _ (by decide))) (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) 0#64 _ rfl c.state rfl
  let u54 := regStep load.actualEntry 144 s 10 (0#64 + a.b.state)
  have p54 : At (a := a) load u54 146 := r53.2
  have v54 : HasWord u54 10 (0#64 + a.b.state) := word_set (validReg _ (by decide)) _
  have r54 := one_addi e p54 (by decide) (src := 2) (dst := 11)
    (.inr (validReg _ (by decide))) (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ (c.sp.regKeep (by decide)) 112 rfl
  let u55 := regStep load.actualEntry 146 u54 11 (frameBase (buffers a) + 112)
  have p55 : At (a := a) load u55 148 := r54.2
  have v55 : HasWord u55 11 (frameBase (buffers a) + 112) := word_set (validReg _ (by decide)) _
  obtain ⟨run,atDest,frame,link⟩ := one_call e p55 (by decide) rfl (-2660) rfl _ (create_target e) (create_aligned e)
  let t := callStep load.actualEntry 148 a.b.create u55
  have sp : HasWord t 2 (frameBase (buffers a)) := ((c.sp.regKeep (by decide)).regKeep (by decide)).callKeep (by decide)
  rw [child_stack a] at sp
  rw [BitVec.zero_add] at v54
  rw [local_address a] at v55
  refine ⟨t,?_,⟨c.frame.mem frame rfl,c.view,c.spill,sp,
    ((c.state.regKeep (by decide)).regKeep (by decide)).callKeep (by decide),((c.output.regKeep (by decide)).regKeep (by decide)).callKeep (by decide),((c.conn.regKeep (by decide)).regKeep (by decide)).callKeep (by decide),
    c.owner,atDest,link,(v54.regKeep (by decide)).callKeep (by decide),v55.callKeep (by decide),
    ((c.bit.regKeep (by decide)).regKeep (by decide)).callKeep (by decide),((c.limit.regKeep (by decide)).regKeep (by decide)).callKeep (by decide),((c.current.regKeep (by decide)).regKeep (by decide)).callKeep (by decide),c.prepared⟩⟩
  have steps := (r53.1.append r54.1).append run
  unfold invokeLog
  rw [e.entry]
  simp only [observe,e.width,List.nil_append,List.cons_append] at steps
  exact steps

end Quic.PeerStream.RISCV64
