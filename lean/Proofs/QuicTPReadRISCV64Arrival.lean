import Proofs.QuicTPReadRISCV64Invoke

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
set_option maxHeartbeats 7000000

variable {l : Load .linuxRV} {a : Invocation} {s : RAMMachine}

open Quic.Vget (relativeAddress)
open Quic.Put24.Contract (Profile)
variable {t : RAMMachine}
variable {m : Bytes} {cur last : Address} {wire : Wire} {i : Nat}

variable {origin : RAMMachine} {k : ReadKind}

structure Arrived (a : Invocation) (k : ReadKind) (origin t : RAMMachine)
    (cur last : Address) (wire : Wire) : Prop where
  pc : t.regs.get? .PC = some (a.b.child .varint)
  frame : CallFrame a t
  returning : t.regs.get? .x1 = some (resume k a.b)
  sp : HasWord t 2 (a.b.fp .linuxRV)
  input : HasWord t 10 (a.b.slot .linuxRV)
  capacity : HasWord t 11 (arg .linuxRV a.b 8)
  output : HasWord t 12 (arg .linuxRV a.b 16)
  size : mappedBytes (mapping a t) (arg .linuxRV a.b 8) 8 = count wire
  kept : Retained origin t
  args : Arguments .linuxRV a.b (bytes a origin) (bytes a t) cur last wire
  data : Stores (fun v => mappedBytes (mapping a t) v 1) (a.b.slot .linuxRV) (window wire)

def invokeLog (k : ReadKind) (b : Buffers) : List Event :=
  [⟨b.entry + BitVec.ofNat 64 (callOffset k),fetchWidth (address b.entry (callOffset k)) (callOffset k),[]⟩]

theorem arrive (e : Loaded l a) (c : Children RAMMachine)
    (h : Caller l a k origin s cur last wire) :
    ∃ t, Route engine .linuxRV a.b c ((invokeLog k a.b).map Observation.step) s t ∧
      Arrived a k origin t cur last wire := by
  let u := callDecoder k a s
  have top : callOffset k ≤ 372 := by cases k <;> decide
  have fw : 0 < fetchWidth (address a.b.entry (callOffset k)) (callOffset k) ∧
      fetchWidth (address a.b.entry (callOffset k)) (callOffset k) ≤ 4 := by
    unfold fetchWidth
    split <;> decide
  have scope : Scoped .linuxRV a.b (invokeLog k a.b) := .cons (e.geometry.observed (d := callOffset k)
    (by change callOffset k + _ ≤ 1088;have := fw.2;omega) fw.1 noAccess) .empty
  obtain ⟨call,pc,frame,ret⟩ := decoderStep k e h.pc
  have path := call.path
  have log : [observe (address a.b.entry (callOffset k)) (callOffset k) s] = invokeLog k a.b := by
    cases k <;> rfl
  rw [log] at path
  have same : bytes a u = bytes a s := bytes_mem_congr rfl
  refine ⟨u,.block path scope,pc,frame,ret,h.sp.callKeep (by decide),h.input.callKeep (by decide),
    h.capacity.callKeep (by decide),h.output.callKeep (by decide),?_,?_,?_,?_⟩
  · exact (mappedWord (e.geometry.argFit (by decide)) same).trans h.args.size
  · intro j hj
    have ipc : j ≠ .PC := by rintro rfl; simp at hj
    have nx : j ≠ .nextPC := by rintro rfl; simp at hj
    have ra : j ≠ .x1 := by rintro rfl; simp at hj
    unfold u callDecoder callStep stage
    rw [read_put_other _ _ _ _ ipc,read_put_other _ _ _ _ ra,read_put_other _ _ _ _ nx,
      read_put_other _ _ _ _ nx,h.kept j hj]
  · rw [same];exact h.args
  · intro i hi
    have data := h.data i hi
    dsimp only at data ⊢
    rw [readByte,same,← readByte];exact data

end Quic.TPRead.RISCV64
