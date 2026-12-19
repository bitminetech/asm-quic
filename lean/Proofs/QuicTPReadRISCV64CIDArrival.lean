import Proofs.QuicTPReadRISCV64CIDArgs
import Proofs.QuicTPReadCIDSpill

noncomputable section
namespace Quic.TPRead.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.TPRead.Registered
open Quic.StreamFree.Registered (wordAt written submem subvalid)
open Quic.HeapAlloc.Registered (offset_nat)

set_option maxRecDepth 50000
set_option maxHeartbeats 700000

variable {l : Load .linuxRV} {a : Invocation} {s : RAMMachine}

open Quic.Vget (relativeAddress)
open Quic.Put24.Contract (Profile)
variable {t : RAMMachine}
variable {m : Bytes} {cur last : Address} {wire : Wire} {i : Nat}


open EthLib.Networking.Quic (Varint)
variable {q : Pending} {id n : Varint} {key : Nat} {v xs : Wire}

variable {k : Identity}

structure CIDArrived (a : Invocation) (t : RAMMachine) (k : Identity)
    (cur last : Address) (wire v : Wire) (q : Pending) : Prop where
  pc : t.regs.get? .PC = some (a.b.child .cid)
  frame : CallFrame a t
  returning : t.regs.get? .x1 = some (cidResume k a.b)
  sp : HasWord t 2 (a.b.fp .linuxRV)
  conn : HasWord t 9 a.b.connection
  cursor : HasWord t 19 cur
  stop : HasWord t 20 a.b.stop
  seen : HasWord t 21 (mask q.seen)
  mem : LoopMemory .linuxRV a.b (bytes a a.initial) (bytes a t) cur wire q (saved a.initial)
  ptr : HasWord t 10 (a.b.slot .linuxRV)
  sizePtr : HasWord t 11 (cell .linuxRV a.b (countOffset .linuxRV))
  record : HasWord t 12 (Quic.Equal.address a.b.connection k.offset)
  output : HasWord t 13 (cell .linuxRV a.b (resultOffset .linuxRV))
  finish : HasWord t 24 last
  count : wordAt (bytes a t) (cell .linuxRV a.b (countOffset .linuxRV)) = BitVec.ofNat 64 v.length
  data : Stores (fun v => mappedBytes (mapping a t) v 1) (a.b.slot .linuxRV) v

def cidInvokeLog (k : Identity) (b : Buffers) : List Event :=
  [⟨b.entry + BitVec.ofNat 64 (cidOffset k),fetchWidth (address b.entry (cidOffset k)) (cidOffset k),[]⟩]

theorem arriveCID (e : Loaded l a) (c : Children RAMMachine)
    (args : CIDArgs l a s k cur last wire v q) :
    ∃ t, Route engine .linuxRV a.b c ((cidInvokeLog k a.b).map Observation.step) s t ∧
      CIDArrived a t k cur last wire v q := by
  have h := args.loop
  let u := callCID k a s
  have top : cidOffset k ≤ 856 := by cases k <;> decide
  have fw : 0 < fetchWidth (address a.b.entry (cidOffset k)) (cidOffset k) ∧
      fetchWidth (address a.b.entry (cidOffset k)) (cidOffset k) ≤ 4 := by
    unfold fetchWidth
    split <;> decide
  have scope : Scoped .linuxRV a.b (cidInvokeLog k a.b) := .cons (e.geometry.observed (d := cidOffset k)
    (by change cidOffset k + _ ≤ 1088;have := fw.2;omega) fw.1 noAccess) .empty
  obtain ⟨call,pc,frame,ret⟩ := cidStep k e h.pc
  have path := call.path
  have log : [observe (address a.b.entry (cidOffset k)) (cidOffset k) s] = cidInvokeLog k a.b := by
    cases k <;> rfl
  rw [log] at path
  have same : bytes a u = bytes a s := bytes_mem_congr rfl
  refine ⟨u,.block path scope,pc,frame,ret,h.sp.callKeep (by decide),h.conn.callKeep (by decide),
    h.cursor.callKeep (by decide),h.stop.callKeep (by decide),h.seen.callKeep (by decide),?_,
    args.ptr.callKeep (by decide),args.sizePtr.callKeep (by decide),args.record.callKeep (by decide),
    args.output.callKeep (by decide),args.finish.callKeep (by decide),?_,?_⟩
  · rw [same];exact h.mem
  · rw [same];exact args.count
  · intro i hi
    have data := args.data i hi
    dsimp only at data ⊢
    rw [readByte,same,← readByte];exact data

end Quic.TPRead.RISCV64
