import Proofs.QuicTPReadRISCV64CIDOperands
import Expected.QuicTPReadRISCV64CID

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


def cidCall (a : Invocation) (k : Identity) : Load .linuxRV :=
  a.calls (cidSite k)

theorem cidKind (k : Identity) :
    (callSite (cidSite k)).kind = .cid := by
  cases k <;> rfl

theorem cidBinding (e : Loaded l a) (k : Identity) :
    (cidCall a k).linkedEntry = Quic.CidIs.RISCV64.linkedEntries.1 ∧
    (cidCall a k).actualEntry = a.b.child .cid ∧
    Quic.CidIs.RISCV64.linkedEntries.2 + (cidCall a k).slide = cidTail a.b ∧
    (cidCall a k).actualCall + 4 = cidResume k a.b := by
  have linked : (cidCall a k).linkedEntry = Quic.CidIs.RISCV64.linkedEntries.1 := by
    have link := (e.link (cidSite k)).1
    cases k <;> exact link
  have placed : (cidCall a k).actualEntry = a.b.child .cid := by
    have pos := e.located.child (cidSite k)
    rw [cidKind] at pos
    exact pos.symm
  refine ⟨linked,placed,?_,?_⟩
  · have off : Quic.CidIs.RISCV64.linkedEntries.2 = Quic.CidIs.RISCV64.linkedEntries.1 - 21424 := by rfl
    change Quic.CidIs.RISCV64.linkedEntries.2 + (cidCall a k).slide = _
    rw [cidTail,← placed,(cidCall a k).entryIdentity,linked,off]
    rw [BitVec.sub_eq_add_neg,BitVec.sub_eq_add_neg,BitVec.add_assoc,
      BitVec.add_comm (-21424 : Address),← BitVec.add_assoc]
  · have ret := cidResumeAddress e k
    exact ret

def nativeArgs (b : Buffers) (k : Identity) : Quic.CidIs.RISCV64.Public :=
  ⟨b.child .cid,cidTail b,b.slot .linuxRV,cell .linuxRV b (countOffset .linuxRV),
    Quic.Equal.address b.connection k.offset,cell .linuxRV b (resultOffset .linuxRV),
    b.stackBase .linuxRV,cidResume k b⟩

theorem CIDArrived.argsEq (h : CIDArrived a s k cur last wire v q) (e : Loaded l a) :
    Quic.CidIs.RISCV64.nativeKey (cidCall a k) (cidGuest a s) = nativeArgs a.b k := by
  obtain ⟨_,placed,target,ret⟩ := cidBinding e k
  have p : s.regs.get? .x10 = some (a.b.slot .linuxRV) := h.ptr
  have n : s.regs.get? .x11 = some (cell .linuxRV a.b (countOffset .linuxRV)) := h.sizePtr
  have recPtr : s.regs.get? .x12 = some (Quic.Equal.address a.b.connection k.offset) := h.record
  have out : s.regs.get? .x13 = some (cell .linuxRV a.b (resultOffset .linuxRV)) := h.output
  have sp : s.regs.get? .x2 = some (a.b.stackBase .linuxRV) := h.sp
  simp only [Quic.CidIs.RISCV64.nativeKey,cidGuest,placed,target,ret,p,n,recPtr,out,sp,Option.getD_some,nativeArgs]

theorem CIDArrived.keyEq (h : CIDArrived a s k cur last wire v q)
    (e : Loaded l a) (allowed : k.allowed (peerContext a) = true) (small : v.length ≤ 20) :
    Quic.CidIs.RISCV64.key (cidCall a k) (cidGuest a s) =
      cidKey .linuxRV a.b k (cidTail a.b) (cidResume k a.b) v.length
        (k.expected (peerContext a)).length := by
  obtain ⟨count,size,_⟩ := h.operands e allowed small
  unfold Quic.CidIs.RISCV64.key
  rw [h.argsEq e]
  dsimp only [nativeArgs,cidGuest]
  rw [count,size]
  rfl

end Quic.TPRead.RISCV64
