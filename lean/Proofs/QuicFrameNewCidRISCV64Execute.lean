import Proofs.QuicFrameNewCidValidity
import Proofs.QuicFrameNewCidSize
import Proofs.QuicFrameNewCidRISCV64Handle

noncomputable section
namespace Quic.FrameNewCid.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes Heap Block Write readLE)
open Quic.HeapFree.Registered (Event inside returnPC)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.FrameNewCid.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)

set_option maxRecDepth 25000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {load : Load .linuxRV} {s t : RAMMachine}


open EthLib.Networking.Quic (Varint)

open Quic.Vget (relativeAddress)

def bodyLog (p : Buffers) (d : Controls) (k : Option Prefix) :=
  validateLog p k (match k with
    | none => []
    | some h => handleLog p h d)

def wholeLog (p : Buffers) (ts : List Nat) (d : Controls) (k : Option Prefix) :=
  pushLog p ++ unpackLog p ++ beginLog p ++
    fieldsLog p p.args (bodyLog p d k) ts ++
    if complete p.stop k then [] else invalidLog p

def Committed (a : Invocation) (t : RAMMachine) :=
  ∃ h : Prefix, metadata a.b (original a) = some h ∧ Complete h a.b.stop ∧
    decoded a = some (payload (cpuRead (original a)) a.b.packet
      h.cursor h.size a.b.stop h.seq h.prior) ∧
    Done 0 a (effect a.b (original a) h (decideFrame (entries a) h.seq h.prior)) t

def Finished (a : Invocation) (t : RAMMachine) :=
  (decoded a = none ∧ Done 2 a (original a) t) ∨ Committed a t

theorem process (e : Loaded load a) {h : Prefix} (q : Validated a load s h) :
    ∃ t, Runs a (match metadata a.b (original a) with
                  | none => []
                  | some x => handleLog a.b x (entries a)) s t ∧ Committed a t := by
  obtain ⟨t,r,out⟩ := handle e rfl q
  rw [q.publicData]
  exact ⟨t,r,h,q.publicData,⟨q.seqBound,q.fits⟩,q.answer,out⟩

theorem execute (e : Loaded load a) :
    ∃ t, Runs a (wholeLog a.b (selectors a.b (original a)) (entries a)
      (metadata a.b (original a))) a.initial t ∧ Finished a t := by
  obtain ⟨u,r,p⟩ := push_all e
  obtain ⟨v,r',uv,pv⟩ := unpack e p
  obtain ⟨w,r'',first,pw⟩ := beginFields e uv pv
  let k := metadata a.b (original a)
  have parsed : ∀ {u : RAMMachine} {seq prior : Varint} {i : Nat},
      Parsed a load u seq prior i →
      ∃ v, Runs a (bodyLog a.b (entries a) k) u v ∧
        (Short a load v ∨ Committed a v) := by
    intro state seq prior i q
    exact validate e _ (Committed a) (fun z => process e z) q
  obtain ⟨y,last,out⟩ := readFields e _ _ parsed first pw
  have path := ((r.append r').append r'').append last
  have result : Short a load y ∨ Committed a y := out.elim Or.inl id
  rw [wholeLog,selectors_eq (m := original a) e.geometry a.input]
  rcases result with bad|ok
  · obtain ⟨none,ep,pt⟩ := bad
    have no : complete a.b.stop (metadata a.b (original a)) = false :=
      failed _ _ none
    rw [no,if_neg (by decide : ¬ false = true)]
    obtain ⟨t,j,done⟩ := invalid e ep pt
    exact ⟨t,path.append j,.inl ⟨none,done⟩⟩
  · have yes : complete a.b.stop (metadata a.b (original a)) = true := by
      obtain ⟨h,eq,z,_⟩ := ok
      rw [eq,complete]
      exact decide_eq_true z.fits
    rw [yes,if_pos rfl,List.append_nil]
    exact ⟨y,path,.inr ok⟩

end Quic.FrameNewCid.RISCV64
