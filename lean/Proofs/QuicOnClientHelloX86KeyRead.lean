import Proofs.QuicOnClientHelloX86KeyFit

namespace Quic.OnClientHello.X86_64.Inner
open X86
open Quic.Baseline Quic.OnClientHello.Registered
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

open Quic.TPRead (Wire)
open Quic.OnEE (word_read malformed)
variable {q : Offers} {mark cur last : Address} {xs ys : Wire} {hi lo : UInt8} {n : Nat}

open Quic.Put24.Contract (Profile)
open Quic.OnEE (extension extension_span)

variable {wire payload : Wire} {tag : Nat}

structure KeyAt (a : Invocation os) (s : Cpu) (off : Nat)
    (cur last : Address) (payload xs ys : Wire) (q : Offers) (mark : Address) : Prop where
  scan : ScanAt a s off q mark
  input : Window a.b (bytes s.mem) (endOf cur payload) last xs ys
  start : s.regs.rax = cur
  size : s.regs.rdx = BitVec.ofNat 64 payload.length
  limit : s.regs.r12 = last
  endPtr : wordAt (bytes s.mem) (cell os.profile a.b 16) = last
  next : s.regs.rcx = endOf cur payload
  bound : payload.length < 65536

def keyReadLog (p : Profile) (b : Buffers) (cur : Address) (α : Type) :=
  keyHeaderLog p b cur α ++ (keyFitLog p b).map Observation.step

theorem readKey (e : Loaded l a) (room : a.b.lengthRoom) (z : DecoderImage a) (rest : Children Cpu)
    (h : EntriesAt a s (loopPC .shares) cur last wire ys q mark)
    (read : extension wire = some (tag,payload,xs)) :
    ∃ t, Route engine os.profile a.b (decodedChildren a rest)
      (keyReadLog os.profile a.b cur rest.Log) s t ∧
      KeyAt a t 2036 (cur+4) last payload xs ys q mark ∧ TagAt a t tag ∧ tag < 65536 := by
  obtain ⟨a0,a1,b0,b1,rfl,group,size⟩ := extension_span read
  have tg : suiteCode a0 a1 = tag := Option.some.inj group
  have len : suiteCode b0 b1 = payload.length := Option.some.inj size
  obtain ⟨u,first,v,key⟩ := keyHeader e z rest h
  rw [tg] at key
  rw [len] at v
  obtain ⟨t,test,checked⟩ := keyFit e room (decodedChildren a rest) v key
  rw [if_neg (by simp)] at checked
  obtain ⟨entry,tagged,next⟩ := checked
  have data := entry.val.input.span
  rw [List.append_assoc] at data
  have extent := entry.val.input.extent
  rw [List.length_append,← Nat.add_assoc] at extent
  have input : Window a.b (bytes t.mem) (endOf (cur+4) payload) last xs ys :=
    ⟨data.advance,by rw [data.endOf_nat];exact extent⟩
  exact ⟨t,first.append test,⟨entry.val.scan,input,entry.val.next,entry.val.value,entry.val.limit,
    entry.endPtr,next,entry.val.bound⟩,tagged,tg ▸ suiteCodeBound _ _⟩

def badKeyLog (p : Profile) (b : Buffers) (cur : Address) (size : Nat) (α : Type) :
    List (Observation (Sum (List Rd16.TraceEvent) α)) :=
  if size < 2 then (oddLog .shares p b).map Observation.step
  else if size < 4 then shortKeySizeLog p b cur α
  else keyReadLog p b cur α ++ (decodeRejectLog p b).map Observation.step

theorem badKey (e : Loaded l a) (room : a.b.lengthRoom) (z : DecoderImage a) (rest : Children Cpu)
    (h : EntriesAt a s (loopPC .shares) cur last wire ys q mark)
    (live : wire ≠ []) (invalid : extension wire = none) :
    ∃ t, Route engine os.profile a.b (decodedChildren a rest)
      (badKeyLog os.profile a.b cur wire.length rest.Log) s t ∧ Rejected a t malformed := by
  match wire with
  | [] => contradiction
  | [b] =>
    rw [badKeyLog,if_pos (by simp)]
    exact oddEntry .shares e (decodedChildren a rest) h
  | a0::a1::tail =>
    rw [badKeyLog,if_neg (by simp)]
    split
    next short =>
      exact shortKeySize e z rest h (by simp only [List.length_cons] at short;omega)
    next full =>
      match tail with
      | [] | [_] => simp at full
      | b0::b1::body =>
        have group : Rd16.reference 2 a0 a1 = some (suiteCode a0 a1) := rfl
        have size : Rd16.reference 2 b0 b1 = some (suiteCode b0 b1) := rfl
        have large : body.length < suiteCode b0 b1 := by
          apply Nat.lt_of_not_ge
          intro ok
          simp [OnEE.extension,OnEE.word,group,size,guard,ok] at invalid
        obtain ⟨u,first,v,key⟩ := keyHeader e z rest h
        obtain ⟨w,test,checked⟩ := keyFit e room (decodedChildren a rest) v key
        rw [if_pos large] at checked
        obtain ⟨t,err,reject⟩ := decodeReject e (decodedChildren a rest)
          checked.exit checked.outside
        exact ⟨_,(first.append test).append err,reject⟩

end Quic.OnClientHello.X86_64.Inner
