import Proofs.QuicPeerStreamRISCV64Reject
import Proofs.QuicPeerStreamPrepared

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

structure Cursor (a : Invocation) (m : Bytes) (k : Nat) (s : RAMMachine) extends Shifted a m s where
  pc : s.regs.get? .PC = some (address (buffers a).entry 132)
  bit : HasWord s 18 (BitVec.ofNat 64 (initiator a.input))
  limit : HasWord s 19 (BitVec.ofNat 64 (ordinal a.input))
  current : HasWord s 20 (BitVec.ofNat 64 k)

theorem orReg (s : RAMMachine) (lhs rhs : regidx) (rd : Nat) (x y : Address)
    (known : ValidReg rd)
    (left : (rX_bits lhs).run s = .ok x s) (right : (rX_bits rhs).run s = .ok y s) :
    (execute_RTYPE rhs lhs (r (BitVec.ofNat 5 rd)) .OR).run s =
      .ok (.Retire_Success ()) (put s (xreg rd) (word rd (x ||| y))) := by
  simp only [execute_RTYPE, run_bind, left, right, run_pure]
  erw [xregWrite _ rd known _]
  rfl

theorem one_or {a : Invocation} {load : Load .linuxRV} (entry : Loaded load a)
    {s : RAMMachine} {off lhs rhs dst : Nat} (h : At (a := a) load s off) (site : off ∈ rvSites)
    (leftKnown : ReadableReg lhs) (rightKnown : ReadableReg rhs) (writes : WritesReg dst) (allow : duringCall (xreg dst))
    (x y : Address) (left : HasWord s lhs x) (right : HasWord s rhs y)
    (encoding : Quic.HeapFree.RISCV64.expand (expand (instructionAt off)) = .RTYPE (r (BitVec.ofNat 5 rhs), r (BitVec.ofNat 5 lhs),
      r (BitVec.ofNat 5 dst), .OR)) :
    let t := regStep load.actualEntry off s dst (x ||| y)
    Runs a [observe (address load.actualEntry off) off s] s t ∧
      At (a := a) load t (off + instructionWidth off) := by
  apply one_reg entry h site writes _ (Or.inl allow)
  unfold executeLeaf
  rw [encoding]
  exact orReg _ _ _ dst x y writes
    (stage_reads _ _ lhs _ leftKnown left) (stage_reads _ _ rhs _ rightKnown right)

def maskLog (p : Buffers) : List Event :=
  [⟨p.entry + 128, 4, []⟩]

theorem mask (e : Loaded load a) (c : Shifted a m s)
    (pc : s.regs.get? .PC = some (address (buffers a).entry 128))
    (id : HasWord s 18 (BitVec.ofNat 64 a.input.id.val))
    (limit : HasWord s 19 (BitVec.ofNat 64 (ordinal a.input)))
    (cur : HasWord s 20 (BitVec.ofNat 64 k)) :
    ∃ t, Runs a (maskLog (buffers a)) s t ∧ Cursor a m k t := by
  have p48 := c.atPC e (off := 128) pc
  have r48 := one_andi e p48 (by decide) (src := 18) (dst := 18)
    (.inr (validReg _ (by decide))) (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ id 1 rfl
  let u49 := regStep load.actualEntry 128 s 18 (BitVec.ofNat 64 a.input.id.val &&& 1)
  have p49 : At (a := a) load u49 132 := r48.2
  have v49 : HasWord u49 18 (BitVec.ofNat 64 a.input.id.val &&& 1) := word_set (validReg _ (by decide)) _
  rw [initiator_eq] at v49
  refine ⟨u49,?_,⟨c.frame.mem p49.frame rfl,c.view,c.spill,
      (c.sp.regKeep (by decide)),(c.state.regKeep (by decide)),(c.output.regKeep (by decide)),(c.conn.regKeep (by decide)),c.owner⟩,
    ?_,v49,(limit.regKeep (by decide)),(cur.regKeep (by decide))⟩
  · have path := r48.1
    simp only [observe,e.width] at path
    unfold maskLog
    rw [e.entry]
    exact path
  · rw [e.entry]; exact p49.pc

def numberLog (p : Buffers) : List Event :=
  [⟨p.entry + 132, 4, []⟩,
   ⟨p.entry + 136, 4, []⟩]

theorem number (e : Loaded load a) (c : Cursor a m k s) (ok : k < 2^60) :
    ∃ t, Runs a (numberLog (buffers a)) s t ∧ Shifted a m t ∧
      t.regs.get? .PC = some (address (buffers a).entry 140) ∧
      HasWord t 18 (BitVec.ofNat 64 (initiator a.input)) ∧ HasWord t 19 (BitVec.ofNat 64 (ordinal a.input)) ∧
      HasWord t 20 (BitVec.ofNat 64 k) ∧ HasWord t 10 (BitVec.ofNat 64 (4*k + initiator a.input)) := by
  have p49 := c.atPC e (off := 132) c.pc
  have r49 := one_slli e p49 (by decide) (src := 20) (dst := 10)
    (.inr (validReg _ (by decide))) (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ c.current 2 rfl
  let u50 := regStep load.actualEntry 132 s 10 (BitVec.ofNat 64 k <<< 2)
  have p50 : At (a := a) load u50 136 := r49.2
  have v50 : HasWord u50 10 (BitVec.ofNat 64 k <<< 2) := word_set (validReg _ (by decide)) _
  have r50 := one_or e p50 (by decide) (lhs := 10) (rhs := 18) (dst := 10)
    (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ _ v50 (c.bit.regKeep (by decide)) rfl
  let u51 := regStep load.actualEntry 136 u50 10 ((BitVec.ofNat 64 k <<< 2) ||| BitVec.ofNat 64 (initiator a.input))
  have p51 : At (a := a) load u51 140 := r50.2
  have v51 : HasWord u51 10 ((BitVec.ofNat 64 k <<< 2) ||| BitVec.ofNat 64 (initiator a.input)) := word_set (validReg _ (by decide)) _
  rw [streamID a.input ok] at v51
  refine ⟨u51,?_,⟨c.frame.mem p51.frame rfl,c.view,c.spill,
      ((c.sp.regKeep (by decide)).regKeep (by decide)),((c.state.regKeep (by decide)).regKeep (by decide)),((c.output.regKeep (by decide)).regKeep (by decide)),((c.conn.regKeep (by decide)).regKeep (by decide)),c.owner⟩,
    ?_,((c.bit.regKeep (by decide)).regKeep (by decide)),((c.limit.regKeep (by decide)).regKeep (by decide)),((c.current.regKeep (by decide)).regKeep (by decide)),v51⟩
  · have run := r49.1.append r50.1
    simp only [observe,e.width,List.cons_append,List.nil_append] at run
    unfold numberLog
    rw [e.entry]
    exact run
  · rw [e.entry]; exact p51.pc

end Quic.PeerStream.RISCV64
