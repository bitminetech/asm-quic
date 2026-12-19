import Proofs.QuicTPReadRISCV64Malformed
import Proofs.QuicTPReadHeader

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

open EthLib.Networking.Quic (Varint)
variable {q : Pending} {tail body : Wire} {id n : Varint}

def headerLog (α : Type) (b : Buffers) (cur : Address) (wire tail : Wire) :
    List (Observation (Sum (List Quic.Vget.TraceEvent) α)) :=
  sizeLog α b cur wire tail ++ (recoverLog .size b).map Observation.step

theorem headerLog_public (α : Type) (b : Buffers) (cur : Address)
    {ctx ctx' : Context} {y ys : Wire} (pub : PublicWire ctx ctx' wire y)
    (left : (Varint.decodeList wire).toOption = some (id,tail))
    (right : (Varint.decodeList y).toOption = some (id,ys)) :
    headerLog α b cur wire tail = headerLog α b cur y ys := by
  obtain ⟨zs,other,_,same⟩ := sizeLog_public α b cur pub left
  rw [other] at right
  cases right
  rw [headerLog,headerLog,same]

theorem readHeader (e : Loaded l a) (z : DecoderGrant a) (rest : Children RAMMachine)
    (h : LoopAt l a s 66 cur wire q)
    (tag : (Varint.decodeList wire).toOption = some (id,tail))
    (size : (Varint.decodeList tail).toOption = some (n,body)) :
    ∃ t, Route engine .linuxRV a.b (decodedChildren a rest)
        (headerLog rest.Log a.b cur wire tail) s t ∧
      LoopAt l a t 234 cur wire q ∧
      HasWord t 10 (headerEnd cur wire tail) ∧ HasWord t 11 (BitVec.ofNat 64 n.val) ∧
      HasWord t 22 (BitVec.ofNat 64 id.val) ∧
      Header a.b (bytes a t) cur wire id n (headerEnd cur wire tail) body ∧
      ∀ charge : rest.Log → Nat, cost (decoderCharge charge)
        (headerLog rest.Log a.b cur wire tail) ≤ 281 := by
  have ne : tail ≠ [] := by
    intro empty
    rw [empty] at size
    contradiction
  obtain ⟨u,path,start,status,stored,⟨m,reply⟩,bound⟩ := readSize e z rest h tag ne
  obtain ⟨t,r,finish,src,value,_,keep⟩ :=
    recover .size e (decodedChildren a rest) start status reply size
  refine ⟨t,path.append r,finish,src,value,?_,(finish.mem.current e.geometry).header tag size,?_⟩
  · exact keep 22 _ (by decide) (by decide) (by decide) stored
  · intro charge
    rw [headerLog,costAppend,costSteps]
    have len : (recoverLog .size a.b).length = 6 := rfl
    have := bound charge
    omega

end Quic.TPRead.RISCV64
