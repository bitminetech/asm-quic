import Proofs.QuicTPReadX86Recover
import Proofs.QuicTPReadX86Truncated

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
variable {q : Pending} {tail : Wire} {v : Varint}

def acceptedTagLog (α : Type) (p : Profile) (b : Buffers) (cur : Address) (wire : Wire) :
    List (Observation (Sum (List Quic.Vget.TraceEvent) α)) :=
  tagLog α p b cur wire ++ (recoverLog .tag p b).map Observation.step

theorem acceptedTagLog_public (α : Type) (p : Profile) (b : Buffers) (cur : Address)
    {ctx ctx' : Context} {x y : Wire} (pub : PublicWire ctx ctx' x y) :
    acceptedTagLog α p b cur x = acceptedTagLog α p b cur y := by
  rw [acceptedTagLog,acceptedTagLog,tagLog_public α p b cur x y pub.size (tag_args pub).2]

theorem acceptedTag (e : Loaded l a) (z : DecoderGrant a) (rest : Children Cpu)
    (h : LoopAt a s 108 cur wire q)
    (ok : (Varint.decodeList wire).toOption = some (v,tail)) :
    ∃ t next, Route engine os.profile a.b (decodedChildren a rest)
        (acceptedTagLog rest.Log os.profile a.b cur wire) s t ∧
      LoopAt a t 235 cur wire q ∧
      t.regs.rax = next ∧ t.regs.rdx = BitVec.ofNat 64 v.val ∧
      next = cur + BitVec.ofNat 64 (Quic.TPRead.width wire) ∧
      cur.toNat < next.toNat ∧ next ≠ 0 ∧ Remaining a.b (bytes t.mem) next tail ∧
      ∀ charge : rest.Log → Nat, cost (decoderCharge charge)
        (acceptedTagLog rest.Log os.profile a.b cur wire) ≤ 140 := by
  have ne : wire ≠ [] := by
    intro empty
    rw [empty] at ok
    contradiction
  obtain ⟨u,r,start,status,⟨m,reply⟩,bound⟩ := readTag e z rest h ne
  obtain ⟨t,path,finish,src,value,_⟩ := recover .tag e (decodedChildren a rest) start status reply ok
  have adv : advance wire = some (v.val,tail) := by rw [advance_eq,ok];rfl
  obtain ⟨lt,nz,remaining⟩ := (finish.mem.current e.geometry).decode adv
  refine ⟨t,_,r.append path,finish,src,value,rfl,lt,nz,remaining,?_⟩
  intro charge
  rw [acceptedTagLog,costAppend,costSteps]
  have len : (recoverLog .tag os.profile a.b).length = 8 := rfl
  have := bound charge
  omega

end Quic.TPRead.X86_64
