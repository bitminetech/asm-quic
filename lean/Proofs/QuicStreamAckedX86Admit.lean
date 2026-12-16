import Proofs.QuicStreamAckedAccessList
import Proofs.QuicStreamAckedX86LaunchData
import Proofs.QuicStreamAckedGeometry

namespace Quic.StreamAcked.X86_64


open X86
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event)
open Quic.Put24.Contract (Load Profile)
open Quic.StreamAcked.Registered

open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.StreamAdvance.X86_64 (MemoryFrame)
set_option maxRecDepth 30000
set_option maxHeartbeats 4200000
set_option linter.unusedSimpArgs false

variable {os : OS} {a : Invocation os} {l : Load os.profile} {s t : Cpu} {p : Buffers}

open Quic.RangesAdd (readWord Interval)
open Quic.HeapAlloc (Write readLE)

variable {d : Children l} {b : Bool} {r : Interval} {m : Bytes} {xs : List Interval}

theorem Inserting.entered (h : Inserting a b s r) (e : Loaded l a) (env : InsertEnv a d)
    (q : Prepared a s m xs) :
    RangesAdd.Registered.Entered (insertModel os) (d.load (addSite b)) s := by
  have bound := bound_calls e d
  have dst := destination bound (addSite b)
  have ret := continuation_eq bound (addSite b)
  refine ⟨?_,h.loans e env q⟩
  let l' := d.load (addSite b)
  change RangesAdd.X86_64.Admitted os.profile l' s
  have lay : RangesAdd.X86_64.layout l' s = addLayout (buffers a) (input a).stream l' := h.layout _
  refine ⟨h.linked e d q,h.pc.trans dst.symm,h.running,h.image env,?_,?_,?_⟩
  · intro i hi
    have all : RangesAdd.X86_64.offsets.all (fun j => decide (j < 298)) = true := by decide +kernel
    have fit := of_decide_eq_true (List.all_eq_true.mp all i hi)
    exact (env.executable b _ (address_inside _ (env.valid b) fit)).2
  · rw [lay]
    exact h.link.trans ret.symm
  · rw [lay]
    exact (e.codeExecutable _ (bound.within _)).2

end Quic.StreamAcked.X86_64
