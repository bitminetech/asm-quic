import Proofs.QuicTPReadRISCV64Length
import Proofs.QuicTPReadOversize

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

def checkedLog (α : Type) (b : Buffers) (cur : Address) (wire tail : Wire) :
    List (Observation (Sum (List Quic.Vget.TraceEvent) α)) :=
  headerLog α b cur wire tail ++ (lengthLog b).map Observation.step

theorem checkedLog_public (α : Type) (b : Buffers) (cur : Address)
    {ctx ctx' : Context} {y ys : Wire} (pub : PublicWire ctx ctx' wire y)
    (left : (Varint.decodeList wire).toOption = some (id,tail))
    (right : (Varint.decodeList y).toOption = some (id,ys)) :
    checkedLog α b cur wire tail = checkedLog α b cur y ys := by
  rw [checkedLog,checkedLog,headerLog_public α b cur pub left right]

theorem checkHeader (e : Loaded l a) (z : DecoderGrant a) (rest : Children RAMMachine)
    (h : LoopAt l a s 66 cur wire q)
    (tag : (Varint.decodeList wire).toOption = some (id,tail))
    (len : (Varint.decodeList tail).toOption = some (n,body)) :
    ∃ t, Route engine .linuxRV a.b (decodedChildren a rest)
        (checkedLog rest.Log a.b cur wire tail) s t ∧
      LoopAt l a t (if body.length < n.val then 1054 else 248) cur wire q ∧
      HasWord t 10 (headerEnd cur wire tail) ∧ HasWord t 23 (BitVec.ofNat 64 n.val) ∧
      HasWord t 22 (BitVec.ofNat 64 id.val) ∧
      Header a.b (bytes a t) cur wire id n (headerEnd cur wire tail) body ∧
      ∀ charge : rest.Log → Nat, cost (decoderCharge charge)
        (checkedLog rest.Log a.b cur wire tail) ≤ 288 := by
  obtain ⟨u,r,h1,src,value,stored,header,bound⟩ := readHeader e z rest h tag len
  obtain ⟨t,path,finish,first,num,kept⟩ :=
    lengthCheck e (decodedChildren a rest) h1 header.nonzero src value stored
  rw [header.distance,number_nat] at finish
  refine ⟨t,r.append path,finish,first,num,kept,
    (finish.mem.current e.geometry).header tag len,?_⟩
  intro charge
  rw [checkedLog,costAppend,costSteps]
  have length : (lengthLog a.b).length = 4 := rfl
  have := bound charge
  omega

theorem oversizeRun (e : Loaded l a) (z : DecoderGrant a) (rest : Children RAMMachine)
    (ok : (Varint.decodeList (incomingWire a.b (bytes a a.initial))).toOption = some (id,tail))
    (len : (Varint.decodeList tail).toOption = some (n,body)) (over : body.length < n.val) :
    ∃ t, Route engine .linuxRV a.b (decodedChildren a rest)
        (malformedLog a.b
          (checkedLog rest.Log a.b a.b.start (incomingWire a.b (bytes a a.initial)) tail)) a.initial t ∧
      First engine .linuxRV a.b (decodedChildren a rest) a.initial t ∧
      (∀ u, First engine .linuxRV a.b (decodedChildren a rest) a.initial u → t = u) ∧
      restores a t ∧ HasWord t 10 8 ∧
      (∀ v : Address, ¬ (a.b.scratch .linuxRV).Contains v →
        bytes a t v.toNat = bytes a a.initial v.toNat) ∧
      outcome (view (bytes a a.initial) a.b.connection) (view (bytes a t) a.b.connection)
        (incomingWire a.b (bytes a a.initial)) 8 ∧
      ∀ charge : rest.Log → Nat, cost (decoderCharge charge)
        (malformedLog a.b
          (checkedLog rest.Log a.b a.b.start (incomingWire a.b (bytes a a.initial)) tail)) ≤ 336 := by
  obtain ⟨ne,invalid⟩ := oversized_field ok len over
  exact malformedRun e rest 288 _ ne invalid (by
    intro s h
    obtain ⟨t,r,finish,_,_,_,_,bound⟩ := checkHeader e z rest h ok len
    rw [if_pos over] at finish
    exact ⟨t,r,finish,bound⟩)

theorem oversizeTrace {d : Invocation} {k : Load .linuxRV}
    (e : Loaded l a) (f : Loaded k d)
    (z : DecoderGrant a) (w : DecoderGrant d) (layoutEq : a.b = d.b)
    {ctx ctx' : Context} (pub : PublicWire ctx ctx'
      (incomingWire a.b (bytes a a.initial)) (incomingWire d.b (bytes d d.initial)))
    (ok : (Varint.decodeList (incomingWire a.b (bytes a a.initial))).toOption = some (id,tail))
    (len : (Varint.decodeList tail).toOption = some (n,body)) (over : body.length < n.val) (rest : Children RAMMachine) :
    ∃ log t u, Route engine .linuxRV a.b (decodedChildren a rest) log a.initial t ∧
      Route engine .linuxRV d.b (decodedChildren d rest) log d.initial u ∧
      HasWord t 10 8 ∧ HasWord u 10 8 := by
  obtain ⟨ys,m,bs,right,other,big⟩ := pub.oversized ok len over
  have logs := checkedLog_public rest.Log a.b a.b.start pub ok right
  obtain ⟨t,r,_,_,_,status,_⟩ := oversizeRun e z rest ok len over
  obtain ⟨u,r',_,_,_,status',_⟩ := oversizeRun f w rest right other big
  refine ⟨_,t,u,r,?_,status,status'⟩
  have same : malformedLog a.b
        (checkedLog rest.Log a.b a.b.start (incomingWire a.b (bytes a a.initial)) tail) =
      malformedLog d.b
        (checkedLog rest.Log d.b d.b.start (incomingWire d.b (bytes d d.initial)) ys) := by
    rw [logs,layoutEq]
  erw [same]
  exact r'

end Quic.TPRead.RISCV64
