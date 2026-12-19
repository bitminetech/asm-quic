import Proofs.QuicFrameStreamARM64Choose

namespace Quic.FrameStream.ARM64

open Arm64
open Quic.Baseline Quic.FrameStream.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.ARM64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 3500000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : State}


open EthLib.Networking.Quic (Varint)

def Prepared (a : Invocation os) (t : State) :=
  Short a t ∨ ∃ h, Chosen a h t ∧ At a t 184

def adjustLog (p : Buffers) (q : Request) (r : Option Header) :=
  measureLog p ++ if r.isSome then choiceLog p q else []

theorem adjust (e : Loaded load a) {id off len : Varint} {i : Nat}
    (d : Parsed a s id off len i) :
    ∃ t, Runs a (adjustLog a.b a.input.q (decoded a.input)) s t ∧ Prepared a t := by
  obtain ⟨u,r,qu,pu⟩ := measure e d
  have result := d.answer
  by_cases bad : a.input.q.stop - i < len.val
  · rw [if_pos bad] at pu
    rw [if_neg (Nat.not_le.mpr bad)] at result
    refine ⟨u,?_,.inl ⟨result,qu.base,pu⟩⟩
    simpa [adjustLog,result] using r
  · rw [if_neg bad] at pu
    rw [if_pos (Nat.le_of_not_lt bad)] at result
    obtain ⟨t,r',ch,pt⟩ := choose e qu pu result
    refine ⟨t,?_,.inr ⟨_,ch,pt⟩⟩
    simpa [adjustLog,result] using r.append r'

def frontLog (os : OS) (b : Buffers) (q : Request) (ts : List Nat) (r : Option Header) :=
  pushLog b ++ unpackLog b ++ beginLog b ++ fieldsLog os b q (adjustLog b q r) ts

theorem front (e : Loaded load a) :
    ∃ t, Runs a (frontLog os a.b a.input.q (selectors a.input) (decoded a.input)) a.initial t ∧
      Prepared a t := by
  obtain ⟨u,r,p⟩ := push_all e
  obtain ⟨v,r',uv,pv⟩ := unpack e p
  obtain ⟨w,r'',first,pw⟩ := beginFields e uv pv
  obtain ⟨t,last,out⟩ := readFields e (adjustLog a.b a.input.q (decoded a.input))
    (Prepared a) (fun h => adjust e h) first pw
  exact ⟨t,((r.append r').append r'').append last,out.elim Or.inl id⟩

end Quic.FrameStream.ARM64
