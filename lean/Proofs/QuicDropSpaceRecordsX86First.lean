import Proofs.QuicRecordAtX86_64
import Proofs.QuicDropSpaceRecordsX86Cost
import Expected.QuicDropSpaceRecordsX86Baseline
import Proofs.QuicDropSpaceRecordsScan

namespace Quic.DropSpaceRecords.X86_64
open X86
open Quic.Baseline (Region)
open Quic.Put24.Contract (Load Profile)

set_option maxHeartbeats 6500000
set_option maxRecDepth 12000
set_option linter.unusedSimpArgs false

open Registered (Input Buffers Loan Valid Loaded Mirrors Fits view offset conn Public)
open Quic.RecordAt.X86_64 (OS ambient nonvolatile)
open Registered (w wn fits separate position)
variable {os : OS} {c : Call os} {s t : Cpu} {m : Mem} {d : Bytes} {k : Public} {i : Nat}


open Quic.SetLossTimer.RFC9002 (Prefix)

def Until (b : Buffers) := Prefix (advance b.base) (fun s => s.rip = b.ret)

private theorem noReturn {p b ret : Val} {n : Nat} (small : (p-b).toNat < n)
    (away : n ≤ (ret-b).toNat) : p ≠ ret := by intro h;rw [h] at small;omega

variable {b : Buffers}

open Quic.RecordAt.X86_64 in
private theorem lookupPrefix {r wr x : Val → Prop} (away : Outside b)
    (e : EqualEntry s (b.base-736) r wr x) : Until b s (call s) := by
  have go (n : Nat) (hn : n ≤ 10) : Until b s (executePrefix n s) := by
    induction n with
    | zero => exact .done _
    | succ n ih =>
      let a := executePrefix n s
      have pc : a.rip = s.rip + w (Quic.RecordAt.X86_64.offsets[n]!) := by
        by_cases h : n < 8
        · exact (prefix_before_store _ e.running n h).2.2.2.2.2.2.1
        · exact (prefix_late _ _ _ _ _ e n (by omega)).2.2.2.2.2.2
      have bound : Quic.RecordAt.X86_64.offsets[n]! < 41 :=
        (by decide +kernel : ∀ j : Fin 10, Quic.RecordAt.X86_64.offsets[j.val]! < 41) ⟨n,hn⟩
      rw [e.ip] at pc
      have here : (a.rip-(b.base-736)).toNat < 41 := by
        rw [pc,BitVec.add_comm,BitVec.add_sub_cancel,w,BitVec.toNat_ofNat];omega
      have dis : ¬ (a.rip-b.base).toNat < 255 := by
        have eq : a.rip-b.base = a.rip-(b.base-736)-736 := by bv_omega
        rw [eq,BitVec.toNat_sub]
        change ¬ (2^64-736+(a.rip-(b.base-736)).toNat)%2^64 < 255
        omega
      refine Prefix.trans (ih (by omega)) (.next (noReturn here away.2.1) ?_ (.done _))
      rw [executePrefix_step s n hn]
      unfold advance activeFetch
      rw [if_neg dis,if_pos here,fetch_prefix _ _ _ _ _ e n hn];rfl
  exact go 10 (by decide)

private theorem spacePrefix {xs : List LeafEvent} (away : Outside b)
    (run : Quic.Space.X86_64.Fetched (b.base-2656) s xs t)
    (inCode : ∀ e ∈ xs, (e.1-(b.base-2656)).toNat < 22) : Until b s t := by
  induction run with
  | done => exact .done _
  | @next s t inst es live fetched rest ih =>
    have here : (s.rip-(b.base-2656)).toNat < 22 := inCode _ List.mem_cons_self
    have dis : ¬ (s.rip-b.base).toNat < 255 := by
      rw [show s.rip-b.base = s.rip-(b.base-2656)-2656 by bv_omega,BitVec.toNat_sub]
      change ¬ (2^64-2656+(s.rip-(b.base-2656)).toNat)%2^64 < 255
      omega
    have dis2 : ¬ (s.rip-(b.base-736)).toNat < 41 := by
      rw [show s.rip-(b.base-736) = s.rip-(b.base-2656)-1920 by bv_omega,BitVec.toNat_sub]
      change ¬ (2^64-1920+(s.rip-(b.base-2656)).toNat)%2^64 < 41
      omega
    refine .next (noReturn here away.2.2.1) ?_ (ih (fun e h => inCode e (List.mem_cons_of_mem _ h)))
    unfold advance activeFetch
    rw [if_neg dis,if_neg dis2,if_pos here,fetched];rfl

private theorem tidyPrefix {xs : List Access} (away : Outside b)
    (run : Quic.RingTidy.X86_64.Fetched (b.base-80) xs s t)
    (inCode : ∀ e ∈ xs, (e.1-(b.base-80)).toNat < 66) : Until b s t := by
  induction run with
  | done => exact .done _
  | @next es s t u inst live fetched effect rest ih =>
    have here : (s.rip-(b.base-80)).toNat < 66 := inCode _ List.mem_cons_self
    have dis : ¬ (s.rip-b.base).toNat < 255 := by
      rw [show s.rip-b.base = s.rip-(b.base-80)-80 by bv_omega,BitVec.toNat_sub]
      change ¬ (2^64-80+(s.rip-(b.base-80)).toNat)%2^64 < 255
      omega
    have dis2 : ¬ (s.rip-(b.base-736)).toNat < 41 := by
      rw [show s.rip-(b.base-736) = s.rip-(b.base-80)+656 by bv_omega,BitVec.toNat_add]
      change ¬ ((s.rip-(b.base-80)).toNat+656)%2^64 < 41
      omega
    have dis3 : ¬ (s.rip-(b.base-2656)).toNat < 22 := by
      rw [show s.rip-(b.base-2656) = s.rip-(b.base-80)+2576 by bv_omega,BitVec.toNat_add]
      change ¬ ((s.rip-(b.base-80)).toNat+2576)%2^64 < 22
      omega
    refine .next (noReturn here away.2.2.2) ?_ (ih (fun e h => inCode e (List.mem_cons_of_mem _ h)))
    unfold advance activeFetch
    rw [if_neg dis,if_neg dis2,if_neg dis3,if_pos here,fetched,← effect];rfl

theorem Route.until {xs : List Access} (away : Outside b) (run : Route b.base s xs t) : Until b s t := by
  induction run with
  | done => exact .done _
  | single live fetch inside =>
    refine .next (noReturn inside away.1) ?_ (.done _)
    unfold advance activeFetch
    rw [if_pos inside,fetch];rfl
  | record e _ _ _ => exact lookupPrefix away e
  | space _ _ run _ ins _ => exact spacePrefix away run ins
  | tidy _ _ run ins _ => exact tidyPrefix away run ins
  | append _ _ ih jh => exact ih.trans jh

end Quic.DropSpaceRecords.X86_64
