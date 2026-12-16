import Proofs.QuicConfirmRISCV64FreeSetup
import Proofs.QuicConfirmRISCV64Finish
import Proofs.QuicDiscardSpaceWord

noncomputable section
namespace Quic.Confirm.Machine.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant)
open Quic.Put24.Contract (Load)
open Quic.Confirm.Registered

open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.HeapFree.RISCV64 (patch)
set_option maxRecDepth 30000
set_option maxHeartbeats 4200000
set_option linter.unusedSimpArgs false


variable {a : Invocation} {l : Load .linuxRV} {d : Children l} {s t : RAMMachine}

set_option maxHeartbeats 540000

def clearTrace (a : Invocation) : List Event :=
  let p := buffers a
  [event p 66 [(.write,connection a+2032,8)]] ++ finishTrace p

theorem clear_run (e : Loaded l a) (h : FreeReturn a s) :
    ∃ u, Steps (buffers a).entry (clearTrace a) s u ∧ Returned a u ∧
      View (buffers a) (arena a u) (DropSpaceRecords.writeWord (arena a s) (index a+2032) 0) := by
  let p := buffers a
  have field := tlsField a
  have pc : At (a := a) l s 66 := ⟨by rw [← buffer_entry e];exact h.pc,h.fixed.1⟩
  have scope : canWrite p (connection a+2032) 8 :=
    ⟨Or.inr (Or.inr rfl),field.aligned e.geometry,Or.inl (field.area e.geometry)⟩
  have run := one_store8 (base := 9) (src := 0) e pc (by decide) (by decide) (by decide)
    (connection a) 0 (connection a+2032) h.connPtr rfl 2032 rfl rfl scope scope.2.1
  let t := storeStep l.actualEntry 66 s (a.physical (connection a+2032)) 8 ((0 : Address).setWidth (8*8))
  have hit : At (a := a) l t 70 := run.2
  have mem : bytes a t = written (bytes a s) (connection a+2032) 0 :=
    storeBytes (s := s) e (field.valid e.geometry) scope 66 0 rfl
  have fixed : Fixed a t := ⟨hit.frame,store_keeps h.fixed.2.1 (by decide) (by decide),
    store_keeps h.fixed.2.2.1 (by decide) (by decide),store_keeps h.fixed.2.2.2 (by decide) (by decide)⟩
  obtain ⟨ctrl,view⟩ := Control.store (orig := arena a s) h.toControl e (fun _ _ => rfl) field 0 mem
    (store_keeps h.sp (by decide) (by decide)) fixed
  obtain ⟨u,tail,ret,same⟩ := finish_run e ctrl (by unfold AtSite; rw [buffer_entry e];exact hit.pc)
  have path : Steps p.entry [event p 66 [(.write,connection a+2032,8)]] s t := by
    have val : s.regs.get? .x9 = some (connection a) := h.connPtr
    have entry : p.entry = l.actualEntry := buffer_entry e
    unfold event
    rw [entry]
    simpa only [observe,reg,val,Option.getD_some] using run.1
  refine ⟨u,path.append tail,ret,?_⟩
  unfold arena
  rw [same]
  rw [DiscardSpace.Registered.word_bytes] at view
  exact view

end Quic.Confirm.Machine.RISCV64
