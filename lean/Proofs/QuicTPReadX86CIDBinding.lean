import Proofs.QuicTPReadX86CIDOperands
import Expected.QuicTPReadX86CID

namespace Quic.TPRead.X86_64
open X86
open Quic.Baseline Quic.TPRead.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc (Bytes)

set_option maxRecDepth 50000
set_option maxHeartbeats 5000000

variable {os : OS} {l : Load os.profile} {a : Invocation os}

open Quic.HeapFree.Registered (inside)
open Quic.StreamFree.Registered (wordAt subvalid)
open Quic.TPWrite.X86_64 (read_word)
variable {s : Cpu}

open Quic.Vget (relativeAddress)
open Quic.TPWrite.X86_64 (byteRead)
variable {t : Cpu}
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
    Quic.CidIs.X86_64.destination (os := cidOS os) (cidCall a k) = cidTail a.b ∧
    (cidCall a k).actualCall + 5 = cidResume k a.b := by
  have linked : (cidCall a k).linkedEntry = (cidOS os).linkedEntries.1 := by
    have link := (e.link (cidSite os k)).1
    cases os <;> cases k <;> exact link
  have placed : (cidCall a k).actualEntry = a.b.child .cid := by
    have pos := e.located.child (cidSite os k)
    rw [cidKind] at pos
    cases os <;> exact pos.symm
  refine ⟨linked,placed,?_,?_⟩
  · have off : (cidOS os).linkedEntries.2 = (cidOS os).linkedEntries.1 - 24064 := by cases os <;> rfl
    change (cidOS os).linkedEntries.2 + (cidCall a k).slide = _
    rw [cidTail,← placed,(cidCall a k).entryIdentity,linked,off]
    rw [BitVec.sub_eq_add_neg,BitVec.sub_eq_add_neg,BitVec.add_assoc,
      BitVec.add_comm (-24064 : Address),← BitVec.add_assoc]
  · have ret := cidResumeAddress e k
    cases os <;> exact ret


theorem CIDArrived.keyEq (h : CIDArrived a s k cur last wire v q)
    (e : Loaded l a) (allowed : k.allowed (peerContext a) = true) (small : v.length ≤ 20) :
    Quic.CidIs.X86_64.key (os := cidOS os) (cidCall a k) s =
      cidKey os.profile a.b k (cidTail a.b) (cidResume k a.b) v.length
        (k.expected (peerContext a)).length := by
  obtain ⟨count,size,_⟩ := h.operands e allowed small
  obtain ⟨_,placed,target,ret⟩ := cidBinding e k
  rw [Quic.CidIs.X86_64.key,Quic.CidIs.X86_64.payload,placed,target,ret,count,size,
    h.ptr,h.sizePtr,h.record,h.output,h.sp]
  rfl

end Quic.TPRead.X86_64
