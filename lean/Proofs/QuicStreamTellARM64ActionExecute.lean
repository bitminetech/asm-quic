import Proofs.QuicStreamTellPosted
import Proofs.QuicStreamTellARM64ActionAdmit
import Proofs.QuicActionARM64Equal


namespace Quic.StreamTell.ARM64
open Quic.Baseline Quic.StreamTell.Registered
open Quic.Put24.Contract (Load)
open Quic.StreamFree.Registered (subvalid submem subinside)
open Quic.TPWrite.ARM64 (read_word)
open Quic.HeapAlloc.Registered (inside_offset)
open Quic.StreamAdvance.ARM64 (bytes_address MemoryFrame)
open Arm64

set_option maxRecDepth 50000
set_option maxHeartbeats 5000000

variable {os : OS} {l : Load os.profile} {a : Invocation os} {i : Fin 5} {s : Arm64.State}
    {kind : Address} {count n : Nat}

theorem actionPolicy {m n : Memory} (h : Action.ARM64.WordStores m n) :
    (∀ q, n.perm q = m.perm q) ∧
    ∀ q w, m.canRead q w = true → n.canRead q w = true := by
  induction h with
  | refl => exact ⟨fun _ => rfl,fun _ _ eq => eq⟩
  | write m v w =>
    exact ⟨Action.ARM64.perm64 m v w,fun q n => HeapAlloc.ARM64.readable_write64 m v q w n⟩
  | trans _ _ h k =>
    exact ⟨fun q => (k.1 q).trans (h.1 q),fun q w eq => k.2 q w (h.2 q w eq)⟩

variable {m : HeapAlloc.Bytes} {slots : List (Nat × Quic.Baseline.Address)}

def actionTrace (a : Invocation os) (i : Fin 5) (count n : Nat) :=
  Action.ARM64.traceAt (actionKey os.profile a.b a.calls i count n)

structure ActionReturn (a : Invocation os) (s t : Arm64.State) (i : Fin 5) : Prop where
  frame : Framed a t
  pc : t.pc = (continuation (a.calls (actionSite os.profile i)))
  value : Action.ARM64.reg t 0 = 0
  live : t.status = .Running
  keep : Action.ARM64.preserved s t

theorem AtAction.execute (k : AtAction a s i) (e : Loaded l a) (z : ActionImage a)
    (data : ActionData os.profile a.b (bytes s.mem) kind count n)
    (bank : Installed os.profile a.b m (bytes s.mem) slots)
    (fresh : ∀ d ∈ slots.map Prod.fst, actionOut os.profile + 8 ≤ d ∨ d+8 ≤ actionOut os.profile)
    (rest : Children Arm64.State) :
    ∃ t, Route engine os.profile a.b (actionChildren a rest) [.nested .action (.inl (actionTrace a i count n))] s t ∧
      (actionTrace a i count n).length ≤ 19 + 4 * (n / 8 - 2) ∧
      ActionReturn a s t i ∧
      Installed os.profile a.b (posted a.b m kind count n) (bytes t.mem)
        ((actionOut os.profile,BitVec.ofNat 64 (24+count))::slots) := by
  have entry := k.establishEntry e z data
  have key := k.key e data
  obtain ⟨_,_,_,tag,_⟩ := k.words e.geometry data
  have value : Action.ARM64.currentKind (actionInput a s) = kind := by
    change s.mem.read64 (s.readReg64 .x1) = _
    rw [k.request];exact tag
  obtain ⟨t,run,status,done,abi,stores⟩ := Action.ARM64.reachedWithStores entry
  rw [key] at run status done
  rw [value] at status done
  rw [data.commit] at status
  have path := actionRoute rest (congrArg some k.pc) entry run
  have bound := Action.ARM64.traceBound (actionOS os) entry.geometry
  rw [key,if_pos (show (actionKey os.profile a.b a.calls i count n).fits from data.enough)] at bound
  have stop := abi.1
  rw [actionTarget] at stop
  have result := data.appended (t := bytes t.mem) e.geometry bank
    (bytes_address s.mem) (bytes_address t.mem) done fresh
  refine ⟨t,path,bound,⟨?_,stop,status,abi.2.1,abi.2.2⟩,result⟩
  apply k.frame.extend
  have policy := actionPolicy stores
  refine ⟨?_,policy.1,policy.2⟩
  intro v hv
  exact done.2.2 v (fun list => hv (.inr (.inl list)))
    (fun output => hv (.inr (.inr (.inr (submem (e.geometry.frameWord (outFits _) (by decide)) output)))))

end Quic.StreamTell.ARM64
