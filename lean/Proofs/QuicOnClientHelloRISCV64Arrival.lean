import Proofs.QuicOnClientHelloReply
import Proofs.QuicOnClientHelloRISCV64Certify

noncomputable section
namespace Quic.OnClientHello.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.OnClientHello.Registered
open Quic.StreamFree.Registered (wordAt written submem subvalid)
open Quic.HeapAlloc.Registered (offset_nat)

set_option maxRecDepth 50000
set_option maxHeartbeats 7000000

variable {l : Load .linuxRV} {a : Invocation} {s : RAMMachine}

open Quic.TPRead (Wire)
open Quic.StreamFree.Registered (wordWritten)

structure Arrived (a : Invocation) (k : Field) (origin t : RAMMachine)
    (cur : Address) (hi lo : UInt8) : Prop where
  pc : t.regs.get? .PC = some (a.b.child .rd16)
  frame : CallFrame a t
  returning : t.regs.get? .x1 = some (resume k a.b)
  sp : HasWord t 2 (a.b.fp .linuxRV)
  arg : HasWord t 10 (slot .linuxRV a.b 0)
  cap : HasWord t 11 (slot .linuxRV a.b 8)
  out : HasWord t 12 (slot .linuxRV a.b 16)
  len : mappedBytes (mapping a t) (slot .linuxRV a.b 8) 8 = 2
  kept : ∀ {j v}, xreg j ≠ .x1 → xreg j ≠ .x10 → xreg j ≠ .x11 → xreg j ≠ .x12 →
    xreg j ≠ .x14 → HasWord origin j v → HasWord t j v
  args : DecoderArgs .linuxRV a.b (bytes a origin) (bytes a t) cur hi lo

def invokeLog (k : Field) (b : Buffers) : List Event :=
  [⟨b.entry + BitVec.ofNat 64 (callOffset k),fetchWidth (address b.entry (callOffset k)) (callOffset k),[]⟩]

theorem arrive (k : Field) (e : Loaded l a) (c : Children RAMMachine)
    {cur : Address} {hi lo : UInt8} {xs : Wire}
    (p0 : At (a := a) l s (wordOffset k)) (sp : HasWord s 2 (a.b.fp .linuxRV))
    (start : HasWord s 10 cur) (two : HasWord s 13 2)
    (input : Span a.b (bytes a s) cur (hi::lo::xs)) :
    ∃ t, Route engine .linuxRV a.b c
      ((prepareLog k a.b cur).map Observation.step ++
       (invokeLog k a.b).map Observation.step) s t ∧
      Arrived a k s t cur hi lo := by
  have g := e.geometry
  obtain ⟨u,pre,here,done,stk,arg,cap,out,kept⟩ := prepareWord k e c p0 sp start two input
  let t := callDecoder k a u
  have top : callOffset k ≤ 1076 := by cases k <;> decide
  have fw : 0 < fetchWidth (address a.b.entry (callOffset k)) (callOffset k) ∧
      fetchWidth (address a.b.entry (callOffset k)) (callOffset k) ≤ 4 := by
    unfold fetchWidth
    split <;> decide
  have scope : Scoped .linuxRV a.b (invokeLog k a.b) := .cons (g.observed (d := callOffset k)
    (by change callOffset k + _ ≤ 1482;have := fw.2;omega) fw.1 noAccess) .empty
  have pc : At (a := a) l u (callOffset k) := here
  obtain ⟨call,target,frame,ret⟩ := decoderStep k e pc
  have path := call.path
  have log : [observe (address a.b.entry (callOffset k)) (callOffset k) u] = invokeLog k a.b := by
    cases k <;> rfl
  rw [log] at path
  have same : bytes a t = bytes a u := bytes_mem_congr rfl
  refine ⟨t,pre.append (.block path scope),target,frame,ret,stk.callKeep (by decide),
    arg.callKeep (by decide),cap.callKeep (by decide),out.callKeep (by decide),?_,?_,?_⟩
  · exact (mappedWord (g.slotValid (i := 8) (n := 8) (by decide) (by decide)) same).trans done.count
  · intro j v ne n0 n1 n2 n4 h
    exact (kept n0 n1 n2 n4 h).callKeep ne
  · rw [same];exact done.args g

end Quic.OnClientHello.RISCV64
