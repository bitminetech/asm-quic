import Proofs.QuicFrameStreamRISCV64Choose

noncomputable section
namespace Quic.FrameStream.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes Heap Block Write readLE)
open Quic.HeapFree.Registered (Event inside returnPC)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.FrameStream.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)

set_option maxRecDepth 25000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {load : Load .linuxRV} {s t : RAMMachine}


open EthLib.Networking.Quic (Varint)

def Prepared (a : Invocation) (load : Load .linuxRV) (t : RAMMachine) :=
  Short a load t ∨ ∃ h, Chosen a h t ∧ At (a := a) load t 154

def adjustLog (p : Buffers) (q : Request) (r : Option Header) :=
  measureLog p ++ if r.isSome then choiceLog p q else []

theorem adjust (e : Loaded load a) {id off len : Varint} {i : Nat}
    (d : Parsed a load s id off len i) :
    ∃ t, Runs a (adjustLog a.b a.input.q (decoded a.input)) s t ∧ Prepared a load t := by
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

def frontLog (b : Buffers) (q : Request) (ts : List Nat) (r : Option Header) :=
  pushLog b ++ unpackLog b ++ beginLog b ++ fieldsLog b q (adjustLog b q r) ts

theorem front (e : Loaded load a) :
    ∃ t, Runs a (frontLog a.b a.input.q (selectors a.input) (decoded a.input)) a.initial t ∧
      Prepared a load t := by
  obtain ⟨u,r,p⟩ := push_all e
  obtain ⟨v,r',uv,pv⟩ := unpack e p
  obtain ⟨w,r'',first,pw⟩ := beginFields e uv pv
  obtain ⟨t,last,out⟩ := readFields e (adjustLog a.b a.input.q (decoded a.input))
    (Prepared a load) (fun h => adjust e h) first pw
  exact ⟨t,((r.append r').append r'').append last,out.elim Or.inl id⟩

end Quic.FrameStream.RISCV64
