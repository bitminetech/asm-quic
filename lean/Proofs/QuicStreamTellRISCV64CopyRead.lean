import Proofs.QuicStreamTellRISCV64CopyFetch

noncomputable section
namespace Quic.StreamTell.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes Heap Block Write readLE)
open Quic.HeapFree.Registered (Event inside returnPC)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.StreamTell.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved submem subvalid)

set_option maxRecDepth 25000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

variable {r : Move} {d : Nat}
variable {a : Invocation} {load : Load .linuxRV} {s t : RAMMachine}


open Quic.Copy.RISCV64 (EntryInput LoopInput setPCs advanceRegister ReadGrant Reachable needsTransfer nextInput enterTail)
open Quic.RISCV64.WordRAM (patchWord)
open Quic.HeapAlloc.Registered (offset_in inside_offset offset_nat)

variable {q : LoopInput} {mode : Bool} {v : Address} {w : Nat}

theorem CallFrame.set (f : CallFrame a s) (v : Address) : CallFrame a (setPCs s v) :=
  (f.next v).pc v

theorem CallFrame.advance (f : CallFrame a s) (v : Address) (r : Register) (val : RegisterType r)
    (ok : ScratchRegister r) : CallFrame a (advanceRegister s v r val) :=
  ((f.next v).update r val (.inl (.inl (.inl ok)))).pc v

theorem copy_read (e : Loaded load a) (g : CallFrame a t) (ok : canRead a.b v w)
    (eq : mappedBytes (mapping a t) v w = mappedBytes (mapping a s) v w) :
    ReadGrant (mapping a s) t v w := by
  obtain ⟨tr,rd,plain,_⟩ := e.reads t g.platform v w ok
  obtain ⟨bits,mode,st,zero,trans⟩ := e.translation t g.platform.regs
  exact ⟨plain,⟨bits,st,zero⟩,(e.live _ g.platform).2.2.2.1,⟨mode,trans⟩,
    ⟨a.physical v,tr,by rw [← eq];exact rd⟩⟩

def SameArena (a : Invocation) (s t : RAMMachine) : Prop :=
  ∀ v : Address, a.b.state.Contains v →
    s.mem[(a.physical v).toNat]? = t.mem[(a.physical v).toNat]?

theorem copy_source (e : Loaded load a) (same : SameArena a s t) (g : CallFrame a t)
    (ok : canRead a.b v w) (hit : inside a.b.state v w) :
    ReadGrant (mapping a s) t v w := by
  apply copy_read e g ok
  apply mappedBytes_eq
  intro i hi
  have eq := same _ (offset_in e.geometry.state hit hi)
  change mappedRead a.physical t _ = mappedRead a.physical s _
  unfold mappedRead address
  rw [eq]

theorem copy_ready (e : Loaded load a) (z : CopyImage a) (k : AtCopy a r d s) :
    Quic.Copy.RISCV64.EntryReady (copyInput a r d s).call (mapping a s) := by
  let d := (copyInput a r d s).call
  have start : CallFrame a d.state := k.frame
  have loaded : CallFrame a (d.loaded (mapping a s)) :=
    start.advance _ _ _ (by simp [ScratchRegister])
  have mask : CallFrame a (d.maskState (mapping a s)) :=
    loaded.advance _ _ _ (by simp [ScratchRegister])
  have guard : CallFrame a (d.guardState (mapping a s)) :=
    mask.advance _ _ _ (by simp [ScratchRegister])
  have align := countAligned e.geometry
  refine ⟨k.destination,k.source,k.size,align,?_,?_,?_,?_,?_,copy_even e z (i := 28) (by decide),?_⟩
  · exact copy_read e (start.next _) ⟨by decide,align,.inr (.inr (.inr (countArea e.geometry)))⟩ rfl
  · have pc : s.regs.get? .PC = some (address (a.b.child .copy) 0) := by
      rw [k.pc,address];simp
    have h := copy_live e z start start (off := 0) (by decide) pc
    rw [show address (a.b.child .copy) 0 = (a.b.child .copy) by simp [address]] at h
    exact h
  · exact copy_live e z start loaded (off := 2) (by decide) (read_put _ _ _)
  · exact copy_live e z start mask (off := 6) (by decide) (read_put _ _ _)
  · exact copy_live e z start guard (off := 8) (by decide) (read_put _ _ _)
  · intro _
    exact copy_live e z start (guard.set _) (off := 10) (by decide) (read_put _ _ _)

end Quic.StreamTell.RISCV64
