import Proofs.QuicTPReadARM64CIDOperands
import Expected.QuicTPReadARM64CID

namespace Quic.TPRead.ARM64
open Quic.Baseline Quic.TPRead.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc (Bytes)

set_option maxRecDepth 50000
set_option maxHeartbeats 5000000

variable {os : OS} {l : Load os.profile} {a : Invocation os}

open Quic.HeapFree.Registered (inside)
open Quic.StreamFree.Registered (wordAt subvalid)
open Quic.TPWrite.ARM64 (read_word)
variable {s : Arm64.State}

open Quic.Vget (relativeAddress)
open Arm64
variable {t : Arm64.State}
variable {m : Bytes} {cur last : Address} {wire : Wire} {i : Nat}


open EthLib.Networking.Quic (Varint)
variable {q : Pending} {id n : Varint} {key : Nat} {v xs : Wire}

variable {k : Identity}


def cidCall {os : OS} (a : Invocation os) (k : Identity) : Load (cidOS os).profile :=
  cidLoad os (a.calls (cidSite os k))

theorem cidKind (os : OS) (k : Identity) :
    (callSite (cidSite os k)).kind = .cid := by
  cases os <;> cases k <;> rfl

theorem cidBinding (e : Loaded l a) (k : Identity) :
    (cidCall a k).linkedEntry = (cidOS os).linkedEntries.1 ∧
    (cidCall a k).actualEntry = a.b.child .cid ∧
    Quic.CidIs.ARM64.destination (os := cidOS os) (cidCall a k) = cidTail a.b ∧
    (cidCall a k).actualCall + 4 = cidResume k a.b := by
  have linked : (cidCall a k).linkedEntry = (cidOS os).linkedEntries.1 := by
    have link := (e.link (cidSite os k)).1
    cases os <;> cases k <;> exact link
  have placed : (cidCall a k).actualEntry = a.b.child .cid := by
    have pos := e.located.child (cidSite os k)
    rw [cidKind] at pos
    cases os <;> exact pos.symm
  refine ⟨linked,placed,?_,?_⟩
  · have off : (cidOS os).linkedEntries.2 = (cidOS os).linkedEntries.1 - 24640 := by cases os <;> rfl
    change (cidOS os).linkedEntries.2 + (cidCall a k).slide = _
    rw [cidTail,← placed,(cidCall a k).entryIdentity,linked,off]
    rw [BitVec.sub_eq_add_neg,BitVec.sub_eq_add_neg,BitVec.add_assoc,
      BitVec.add_comm (-24640 : Address),← BitVec.add_assoc]
  · have ret := cidResumeAddress e k
    cases os <;> exact ret


theorem CIDArrived.keyEq (h : CIDArrived a s k cur last wire v q)
    (e : Loaded l a) (allowed : k.allowed (peerContext a) = true) (small : v.length ≤ 20) :
    Quic.CidIs.ARM64.key (os := cidOS os) (cidCall a k) s =
      cidKey os.profile a.b k (cidTail a.b) (cidResume k a.b) v.length
        (k.expected (peerContext a)).length := by
  obtain ⟨count,size,_⟩ := h.operands e allowed small
  obtain ⟨_,placed,target,ret⟩ := cidBinding e k
  have p : s.readReg64 .x0 = a.b.slot os.profile := h.ptr
  have n : s.readReg64 .x1 = cell os.profile a.b (countOffset os.profile) := h.sizePtr
  have m : s.readReg64 .x2 = Quic.Equal.address a.b.connection k.offset := h.record
  have out : s.readReg64 .x3 = cell os.profile a.b (resultOffset os.profile) := h.output
  have sp : s.sp = a.b.stackBase os.profile := by rw [h.sp];cases os <;> rfl
  rw [Quic.CidIs.ARM64.key,Quic.CidIs.ARM64.payload,placed,target,ret,count,size,
    p,n,m,out,sp]
  rfl

end Quic.TPRead.ARM64
