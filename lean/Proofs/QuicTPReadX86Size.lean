import Proofs.QuicTPReadX86SizeStart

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
variable {q : Pending} {tail : Wire} {id : Varint}

def sizeInputLog (α : Type) (p : Profile) (b : Buffers) (cur : Address) (wire : Wire) :
    List (Observation (Sum (List Quic.Vget.TraceEvent) α)) :=
  acceptedTagLog α p b cur wire ++ (sizeMoves p b).map Observation.step

theorem sizeInput (e : Loaded l a) (z : DecoderGrant a) (rest : Children Cpu)
    (h : LoopAt a s 108 cur wire q)
    (ok : (Varint.decodeList wire).toOption = some (id,tail)) :
    ∃ t, Route engine os.profile a.b (decodedChildren a rest)
        (sizeInputLog rest.Log os.profile a.b cur wire) s t ∧
      LoopAt a t 255 cur wire q ∧
      t.regs.rdi = (cur + BitVec.ofNat 64 (Quic.TPRead.width wire)) ∧ t.regs.rsi = a.b.stop ∧
      wordAt (bytes t.mem) (cell os.profile a.b 8) = BitVec.ofNat 64 id.val ∧
      Remaining a.b (bytes t.mem) (cur + BitVec.ofNat 64 (Quic.TPRead.width wire)) tail ∧
      ∀ charge : rest.Log → Nat, cost (decoderCharge charge)
        (sizeInputLog rest.Log os.profile a.b cur wire) ≤ 145 := by
  obtain ⟨u,next,r,start,src,tag,eq,_,nz,_,bound⟩ := acceptedTag e z rest h ok
  rw [eq] at src nz
  obtain ⟨t,path,finish,source,stop,store⟩ :=
    sizeStart e (decodedChildren a rest) start src tag nz
  have adv : advance wire = some (id.val,tail) := by rw [advance_eq,ok];rfl
  refine ⟨t,r.append path,finish,source,stop,store,
    ((finish.mem.current e.geometry).decode adv).2.2,?_⟩
  intro charge
  rw [sizeInputLog,costAppend,costSteps]
  have len : (sizeMoves os.profile a.b).length = 5 := rfl
  have := bound charge
  omega

def sizeLog (α : Type) (p : Profile) (b : Buffers) (cur : Address) (wire tail : Wire) :
    List (Observation (Sum (List Quic.Vget.TraceEvent) α)) :=
  sizeInputLog α p b cur wire ++
    windowLog α .size p b (cur + BitVec.ofNat 64 (Quic.TPRead.width wire)) tail

theorem sizeLog_public (α : Type) (p : Profile) (b : Buffers) (cur : Address)
    {ctx ctx' : Context} {y : Wire} (pub : PublicWire ctx ctx' wire y)
    (ok : (Varint.decodeList wire).toOption = some (id,tail)) :
    ∃ ys, (Varint.decodeList y).toOption = some (id,ys) ∧ tail.length = ys.length ∧
      sizeLog α p b cur wire tail = sizeLog α p b cur y ys := by
  obtain ⟨ys,right,span,_,wid⟩ := length_args pub ok
  refine ⟨ys,right,span,?_⟩
  rw [sizeLog,sizeLog,sizeInputLog,sizeInputLog,acceptedTagLog_public α p b cur pub,
    windowLog_public α .size p b _ tail ys span wid,(tag_args pub).2]

theorem readSize (e : Loaded l a) (z : DecoderGrant a) (rest : Children Cpu)
    (h : LoopAt a s 108 cur wire q)
    (ok : (Varint.decodeList wire).toOption = some (id,tail)) (ne : tail ≠ []) :
    ∃ t, Route engine os.profile a.b (decodedChildren a rest)
        (sizeLog rest.Log os.profile a.b cur wire tail) s t ∧
      LoopAt a t 333 cur wire q ∧ t.regs.rax = decodedStatus tail ∧
      wordAt (bytes t.mem) (cell os.profile a.b 8) = BitVec.ofNat 64 id.val ∧
      (∃ m, Reply os.profile a.b m (bytes t.mem)
        (cur + BitVec.ofNat 64 (Quic.TPRead.width wire)) a.b.stop tail) ∧
      ∀ charge : rest.Log → Nat, cost (decoderCharge charge)
        (sizeLog rest.Log os.profile a.b cur wire tail) ≤ 273 := by
  obtain ⟨u,r,start,src,stop,tag,remaining,bound⟩ := sizeInput e z rest h ok
  obtain ⟨t,path,back,limit⟩ := decodeWindow .size e z rest remaining.segment ne
    start.frame start.live start.pc start.sp src stop start.df
  refine ⟨t,r.append path,start.back e back,back.status,?_,⟨_,back.reply⟩,?_⟩
  · rw [back.reply.args.change.word e.geometry (by cases os <;> decide),tag]
  · intro charge
    rw [sizeLog,costAppend]
    have := bound charge
    have := limit charge
    omega

end Quic.TPRead.X86_64
