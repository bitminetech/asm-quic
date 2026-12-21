import Proofs.QuicFrameAckPairOutside
import Proofs.QuicFrameAckRISCV64SingleCall
import Proofs.QuicV2RISCV64Equal

noncomputable section
namespace Quic.FrameAck.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.Baseline (Region)
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView)
open Quic.Put24.Contract (Load)
open Quic.FrameAck.Registered
open Quic.StreamFree.Registered (wordAt submem subvalid subinside)
open Quic.HeapAlloc.Registered (offset_nat offset_in inside_offset)
open Quic.Vget (relativeAddress)
open Quic.TPRead (Stores)
open PairCall (stack output)
open Quic.V2.RISCV64 (Guest Grants slot outAt savePhys)

set_option maxRecDepth 50000
set_option maxHeartbeats 5000000
variable {l : Load .linuxRV} {a : Invocation} {s t : RAMMachine} {wire : Wire}
  {i n : Nat} {v : Address}

structure PairReady (a : Invocation) (s : RAMMachine) (wire : Wire) : Prop where
  pc : s.regs.get? .PC = some (a.b.child .pair)
  frame : CallFrame a s
  returning : s.regs.get? .x1 = some (resume a.b .extra)
  sp : HasWord s 2 (childSP .linuxRV a.b)
  input : HasWord s 10 (a.b.slot .linuxRV)
  capacity : HasWord s 11 (arg .linuxRV a.b 16)
  output : HasWord s 12 (arg .linuxRV a.b 24)
  size : mappedBytes (mapping a s) (arg .linuxRV a.b 16) 8 = clipped .extra wire
  data : Stores (mappedRead a.physical s) (a.b.slot .linuxRV) (window .extra wire)

def pairSaved (s : RAMMachine) (i : Nat) : Address :=
  [reg s .x1,reg s .x8,reg s .x9,reg s .x18,reg s .x19,reg s .x20,reg s .x21,reg s .x22,reg s .x23,reg s .x24,reg s .x25,reg s .x26,reg s .x27][i]!

def pairGuest (a : Invocation) (s : RAMMachine) : Guest :=
  ⟨a.calls (PairCall.site .linuxRV),s,childSP .linuxRV a.b,a.b.slot .linuxRV,
    arg .linuxRV a.b 16,arg .linuxRV a.b 24,pairSaved s,a.physical,
    PairCall.loan .linuxRV a.b a.executable,reg s .mstatus,0x0013⟩

theorem pairBase (e : Loaded l a) (s : RAMMachine) :
    (pairGuest a s).base = a.b.child .pair := (Call.extra.target e.located).symm

theorem pairLeaf (e : Loaded l a) (s : RAMMachine) :
    (pairGuest a s).leaf = a.b.child .single := PairCall.leaf e.located e.link

theorem pairResume (e : Loaded l a) (s : RAMMachine) :
    (pairGuest a s).resume = resume a.b .extra := PairCall.resume e.incoming.1 e.located e.link

theorem pairFP (a : Invocation) (s : RAMMachine) :
    (pairGuest a s).fp = (stack .linuxRV a.b).base := rfl

theorem PairReady.len (h : PairReady a s wire) :
    (pairGuest a s).n = clipped .extra wire := h.size

theorem PairReady.bound (h : PairReady a s wire) : (pairGuest a s).n.toNat ≤ 16 := by
  rw [h.len,PairCall.length]
  exact window_le _ _

theorem PairReady.key (h : PairReady a s wire) (e : Loaded l a) :
    (pairGuest a s).key = PairCall.key .linuxRV a.b wire := by
  rw [Guest.key,h.len]
  exact PairCall.identify e.incoming.1 e.located e.link h.data

theorem PairReady.layout (h : PairReady a s wire) :
    PairCall.Layout .linuxRV a.b (pairGuest a s).key :=
  ⟨rfl,rfl,rfl,rfl,h.bound⟩

theorem PairReady.bytes (h : PairReady a s wire) :
    (pairGuest a s).input = window .extra wire := by
  rw [Guest.input,h.len]
  exact PairCall.input h.data

theorem getReg (s : RAMMachine) (r : Register) [Inhabited (RegisterType r)]
    (ok : (s.regs.get? r).isSome) : s.regs.get? r = some (reg s r) := by
  unfold reg
  cases eq : s.regs.get? r <;> simp_all

theorem PairReady.original (h : PairReady a s wire) (e : Loaded l a) (j : Fin 13) :
    s.regs.get? (V2.RISCV64.restoreRegister j) = some (V2.RISCV64.restoreValue j (pairSaved s j.val)) := by
  have cases : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 ∨ j = 9 ∨ j = 10 ∨ j = 11 ∨ j = 12 := by omega
  rcases cases with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact getReg s .x1 (by rw [h.returning];rfl)
  · exact getReg s .x8 (h.frame.present _ (by decide) (e.registers _ (by decide)))
  · exact getReg s .x9 (h.frame.present _ (by decide) (e.registers _ (by decide)))
  · exact getReg s .x18 (h.frame.present _ (by decide) (e.registers _ (by decide)))
  · exact getReg s .x19 (h.frame.present _ (by decide) (e.registers _ (by decide)))
  · exact getReg s .x20 (h.frame.present _ (by decide) (e.registers _ (by decide)))
  · exact getReg s .x21 (h.frame.present _ (by decide) (e.registers _ (by decide)))
  · exact getReg s .x22 (h.frame.present _ (by decide) (e.registers _ (by decide)))
  · exact getReg s .x23 (h.frame.present _ (by decide) (e.registers _ (by decide)))
  · exact getReg s .x24 (h.frame.present _ (by decide) (e.registers _ (by decide)))
  · exact getReg s .x25 (h.frame.present _ (by decide) (e.registers _ (by decide)))
  · exact getReg s .x26 (h.frame.present _ (by decide) (e.registers _ (by decide)))
  · exact getReg s .x27 (h.frame.present _ (by decide) (e.registers _ (by decide)))

end Quic.FrameAck.RISCV64
