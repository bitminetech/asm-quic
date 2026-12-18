import Proofs.QuicCertExtsBaseline
import Proofs.QuicCertExtsRISCV64Engine
import Expected.QuicCertExtsRISCV64Machine
import Proofs.QuicCertExtsRISCV64Finish
import Proofs.QuicCertExtsRISCV64ScanLoop

noncomputable section
namespace Quic.CertExts.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes Heap Block Write readLE)
open Quic.HeapFree.Registered (Event inside returnPC)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.CertExts.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)

set_option maxRecDepth 25000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {load : Load .linuxRV} {s t : RAMMachine}



open EthLib.Serialization

def outerSteps (b : Buffers) (x : Input) : Option Der.Header → List Observation
  | none => refusal b
  | some h =>
    if h.tag = 0x30 ∧ h.stop = x.size then
      let body := (h.value x).content
      scanSteps b h.start body (body.size+1) 0 (.initial h.start) []
    else refusal b

theorem runOuter (e : Loaded load a) (c : Opened a s (next a.input 0)) :
    let events := outerSteps a.b a.input (next a.input 0)
    Answers a s events (reference a.input) ∧ cost events ≤ 6149000 := by
  rw [reference_outer _ e.source.limit]
  unfold outer
  cases parsed : next a.input 0 with
  | none =>
    rw [parsed] at c
    exact ⟨refused e c,by rw [outerSteps,refusalCost];decide⟩
  | some h =>
    rw [parsed,Opened] at c
    simp only [outerSteps]
    by_cases ok : h.tag = 0x30 ∧ h.stop = a.input.size
    · rw [if_pos ok] at c
      simp only [if_pos ok]
      obtain ⟨ans,bound⟩ := scanLoop e ((h.value a.input).content.size+1) (by omega) c
        (Consistent.initial _) (rows := []) rfl Locations.empty
      refine ⟨ans,?_⟩
      have := c.scan.fits
      have := e.source.limit
      unfold reserve at bound
      omega
    · rw [if_neg ok] at c
      simp only [if_neg ok,refusalCost]
      exact ⟨refused e c,by decide⟩

def totalSteps (b : Buffers) (x : Input) :=
  openLog b x ++ (outerSteps b x (next x 0) ++ finishLog b)

theorem total (e : Loaded load a) :
    ∃ t, Completed machine a t (totalSteps a.b a.input) := by
  obtain ⟨s,r,h⟩ := openWrapper e
  obtain ⟨⟨u,q,c⟩,bound⟩ := runOuter e h
  obtain ⟨t,k,d,v,w,z⟩ := finishResult e c
  refine ⟨t,.append r (.append q k),?_,⟨d.status,v,w,z⟩,?_,d.abi,?_⟩
  · exact d.pc
  · exact d.frame.2
  · have := openBound a.b a.input
    have := finishBound a.b
    simp only [totalSteps,cost_append,budget]
    omega

theorem verified : Equal (requirements machine) := by
  apply Registered.implements (m := machine)
    (fun a es => es = totalSteps a.b a.input) deterministic
  · intro l a h
    exact ⟨h.geometry,h.source⟩
  · intro l a h
    obtain ⟨t,ok⟩ := total h
    exact ⟨t,_,ok,rfl⟩
  · intro l a es l' d fs _ _ x y pub
    have eq : a.b = d.b ∧ a.input = d.input := pub
    change es = totalSteps a.b a.input at x
    change fs = totalSteps d.b d.input at y
    rw [x,y,eq.1,eq.2]

theorem linux_equal : LinuxExpected := verified
end Quic.CertExts.RISCV64
