import Proofs.QuicTPReadRISCV64Recover
import Proofs.QuicTPReadRISCV64Truncated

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
variable {q : Pending} {tail : Wire} {v : Varint}

def acceptedTagLog (α : Type) (b : Buffers) (cur : Address) (wire : Wire) :
    List (Observation (Sum (List Quic.Vget.TraceEvent) α)) :=
  tagLog α b cur wire ++ (recoverLog .tag b).map Observation.step

theorem acceptedTagLog_public (α : Type) (b : Buffers) (cur : Address)
    {ctx ctx' : Context} {x y : Wire} (pub : PublicWire ctx ctx' x y) :
    acceptedTagLog α b cur x = acceptedTagLog α b cur y := by
  rw [acceptedTagLog,acceptedTagLog,tagLog_public α b cur x y pub.size (tag_args pub).2]

theorem acceptedTag (e : Loaded l a) (z : DecoderGrant a) (rest : Children RAMMachine)
    (h : LoopAt l a s 66 cur wire q)
    (ok : (Varint.decodeList wire).toOption = some (v,tail)) :
    ∃ t next, Route engine .linuxRV a.b (decodedChildren a rest)
        (acceptedTagLog rest.Log a.b cur wire) s t ∧
      LoopAt l a t 150 cur wire q ∧
      HasWord t 10 next ∧ HasWord t 11 (BitVec.ofNat 64 v.val) ∧
      next = cur + BitVec.ofNat 64 (Quic.TPRead.width wire) ∧
      cur.toNat < next.toNat ∧ next ≠ 0 ∧ Remaining a.b (bytes a t) next tail ∧
      ∀ charge : rest.Log → Nat, cost (decoderCharge charge)
        (acceptedTagLog rest.Log a.b cur wire) ≤ 140 := by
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
  have len : (recoverLog .tag a.b).length = 6 := rfl
  have := bound charge
  omega

end Quic.TPRead.RISCV64
