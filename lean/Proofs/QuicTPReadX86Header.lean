import Proofs.QuicTPReadX86Malformed
import Proofs.QuicTPReadHeader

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
variable {q : Pending} {tail body : Wire} {id n : Varint}

def headerLog (α : Type) (p : Profile) (b : Buffers) (cur : Address) (wire tail : Wire) :
    List (Observation (Sum (List Quic.Vget.TraceEvent) α)) :=
  sizeLog α p b cur wire tail ++ (recoverLog .size p b).map Observation.step

theorem headerLog_public (α : Type) (p : Profile) (b : Buffers) (cur : Address)
    {ctx ctx' : Context} {y ys : Wire} (pub : PublicWire ctx ctx' wire y)
    (left : (Varint.decodeList wire).toOption = some (id,tail))
    (right : (Varint.decodeList y).toOption = some (id,ys)) :
    headerLog α p b cur wire tail = headerLog α p b cur y ys := by
  obtain ⟨zs,other,_,same⟩ := sizeLog_public α p b cur pub left
  rw [other] at right
  cases right
  rw [headerLog,headerLog,same]

theorem readHeader (e : Loaded l a) (z : DecoderGrant a) (rest : Children Cpu)
    (h : LoopAt a s 108 cur wire q)
    (tag : (Varint.decodeList wire).toOption = some (id,tail))
    (size : (Varint.decodeList tail).toOption = some (n,body)) :
    ∃ t, Route engine os.profile a.b (decodedChildren a rest)
        (headerLog rest.Log os.profile a.b cur wire tail) s t ∧
      LoopAt a t 367 cur wire q ∧
      t.regs.rax = headerEnd cur wire tail ∧ t.regs.rdx = BitVec.ofNat 64 n.val ∧
      wordAt (bytes t.mem) (cell os.profile a.b 8) = BitVec.ofNat 64 id.val ∧
      Header a.b (bytes t.mem) cur wire id n (headerEnd cur wire tail) body ∧
      ∀ charge : rest.Log → Nat, cost (decoderCharge charge)
        (headerLog rest.Log os.profile a.b cur wire tail) ≤ 281 := by
  have ne : tail ≠ [] := by
    intro empty
    rw [empty] at size
    contradiction
  obtain ⟨u,path,start,status,stored,⟨m,reply⟩,bound⟩ := readSize e z rest h tag ne
  obtain ⟨t,r,finish,src,value,same⟩ :=
    recover .size e (decodedChildren a rest) start status reply size
  refine ⟨t,path.append r,finish,src,value,?_,(finish.mem.current e.geometry).header tag size,?_⟩
  · rw [same,stored]
  · intro charge
    rw [headerLog,costAppend,costSteps]
    have len : (recoverLog .size os.profile a.b).length = 8 := rfl
    have := bound charge
    omega

end Quic.TPRead.X86_64
