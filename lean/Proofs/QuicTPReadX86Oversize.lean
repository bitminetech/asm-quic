import Proofs.QuicTPReadX86Length
import Proofs.QuicTPReadOversize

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

def checkedLog (α : Type) (p : Profile) (b : Buffers) (cur : Address) (wire tail : Wire) :
    List (Observation (Sum (List Quic.Vget.TraceEvent) α)) :=
  headerLog α p b cur wire tail ++ (lengthLog p b).map Observation.step

theorem checkedLog_public (α : Type) (p : Profile) (b : Buffers) (cur : Address)
    {ctx ctx' : Context} {y ys : Wire} (pub : PublicWire ctx ctx' wire y)
    (left : (Varint.decodeList wire).toOption = some (id,tail))
    (right : (Varint.decodeList y).toOption = some (id,ys)) :
    checkedLog α p b cur wire tail = checkedLog α p b cur y ys := by
  rw [checkedLog,checkedLog,headerLog_public α p b cur pub left right]

theorem checkHeader (e : Loaded l a) (z : DecoderGrant a) (rest : Children Cpu)
    (h : LoopAt a s 108 cur wire q)
    (tag : (Varint.decodeList wire).toOption = some (id,tail))
    (len : (Varint.decodeList tail).toOption = some (n,body)) :
    ∃ t, Route engine os.profile a.b (decodedChildren a rest)
        (checkedLog rest.Log os.profile a.b cur wire tail) s t ∧
      LoopAt a t (if body.length < n.val then 1441 else 396) cur wire q ∧
      t.regs.rax = headerEnd cur wire tail ∧ t.regs.rdx = BitVec.ofNat 64 n.val ∧
      wordAt (bytes t.mem) (cell os.profile a.b 16) = BitVec.ofNat 64 n.val ∧
      wordAt (bytes t.mem) (cell os.profile a.b 8) = BitVec.ofNat 64 id.val ∧
      Header a.b (bytes t.mem) cur wire id n (headerEnd cur wire tail) body ∧
      ∀ charge : rest.Log → Nat, cost (decoderCharge charge)
        (checkedLog rest.Log os.profile a.b cur wire tail) ≤ 288 := by
  obtain ⟨u,r,h1,src,value,stored,header,bound⟩ := readHeader e z rest h tag len
  obtain ⟨t,path,finish,first,num,kept,spill⟩ :=
    lengthCheck e (decodedChildren a rest) h1 header.nonzero src value stored
  rw [header.distance,number_nat] at finish
  refine ⟨t,r.append path,finish,first,num,spill,kept,
    (finish.mem.current e.geometry).header tag len,?_⟩
  intro charge
  rw [checkedLog,costAppend,costSteps]
  have length : (lengthLog os.profile a.b).length = 7 := rfl
  have := bound charge
  omega

theorem oversizeRun (e : Loaded l a) (z : DecoderGrant a) (rest : Children Cpu)
    (ok : (Varint.decodeList (incomingWire a.b (bytes a.initial.mem))).toOption = some (id,tail))
    (len : (Varint.decodeList tail).toOption = some (n,body)) (over : body.length < n.val) :
    ∃ t, Route engine os.profile a.b (decodedChildren a rest)
        (malformedLog os.profile a.b
          (checkedLog rest.Log os.profile a.b a.b.start (incomingWire a.b (bytes a.initial.mem)) tail)) a.initial t ∧
      First engine os.profile a.b (decodedChildren a rest) a.initial t ∧
      (∀ u, First engine os.profile a.b (decodedChildren a rest) a.initial u → t = u) ∧
      restores a t ∧ t.regs.rax = 8 ∧
      (∀ v : Address, ¬ (a.b.scratch os.profile).Contains v →
        bytes t.mem v.toNat = bytes a.initial.mem v.toNat) ∧
      outcome (view (bytes a.initial.mem) a.b.connection) (view (bytes t.mem) a.b.connection)
        (incomingWire a.b (bytes a.initial.mem)) 8 ∧
      ∀ charge : rest.Log → Nat, cost (decoderCharge charge)
        (malformedLog os.profile a.b
          (checkedLog rest.Log os.profile a.b a.b.start (incomingWire a.b (bytes a.initial.mem)) tail)) ≤ 336 := by
  obtain ⟨ne,invalid⟩ := oversized_field ok len over
  exact malformedRun e rest 288 _ ne invalid (by
    intro s h
    obtain ⟨t,r,finish,_,_,_,_,_,bound⟩ := checkHeader e z rest h ok len
    rw [if_pos over] at finish
    exact ⟨t,r,finish,bound⟩)

theorem oversizeTrace {d : Invocation os} {k : Load os.profile}
    (e : Loaded l a) (f : Loaded k d)
    (z : DecoderGrant a) (w : DecoderGrant d) (layoutEq : a.b = d.b)
    {ctx ctx' : Context} (pub : PublicWire ctx ctx'
      (incomingWire a.b (bytes a.initial.mem)) (incomingWire d.b (bytes d.initial.mem)))
    (ok : (Varint.decodeList (incomingWire a.b (bytes a.initial.mem))).toOption = some (id,tail))
    (len : (Varint.decodeList tail).toOption = some (n,body)) (over : body.length < n.val) (rest : Children Cpu) :
    ∃ log t u, Route engine os.profile a.b (decodedChildren a rest) log a.initial t ∧
      Route engine os.profile d.b (decodedChildren d rest) log d.initial u ∧
      t.regs.rax = 8 ∧ u.regs.rax = 8 := by
  obtain ⟨ys,m,bs,right,other,big⟩ := pub.oversized ok len over
  have logs := checkedLog_public rest.Log os.profile a.b a.b.start pub ok right
  obtain ⟨t,r,_,_,_,status,_⟩ := oversizeRun e z rest ok len over
  obtain ⟨u,r',_,_,_,status',_⟩ := oversizeRun f w rest right other big
  refine ⟨_,t,u,r,?_,status,status'⟩
  have same : malformedLog os.profile a.b
        (checkedLog rest.Log os.profile a.b a.b.start (incomingWire a.b (bytes a.initial.mem)) tail) =
      malformedLog os.profile d.b
        (checkedLog rest.Log os.profile d.b d.b.start (incomingWire d.b (bytes d.initial.mem)) ys) := by
    rw [logs,layoutEq]
  erw [same]
  exact r'

end Quic.TPRead.X86_64
