import Proofs.QuicCertExtsBaseline
import Proofs.QuicCertExtsARM64Engine
import Expected.QuicCertExtsARM64Machine
import Proofs.QuicCertExtsARM64Finish
import Proofs.QuicCertExtsARM64ScanLoop

namespace Quic.CertExts.ARM64

open Arm64
open Quic.Baseline Quic.CertExts.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.ARM64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 3500000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : State}



open EthLib.Serialization

def outerSteps (b : Buffers) (x : Input) (os : OS) : Option Der.Header → List Observation
  | none => refusal b
  | some h =>
    if h.tag = 0x30 ∧ h.stop = x.size then
      let body := (h.value x).content
      scanSteps b os h.start body (body.size+1) 0 (.initial h.start) []
    else refusal b

theorem runOuter (e : Loaded load a) (c : Opened a s (next a.input 0)) :
    let events := outerSteps a.b a.input os (next a.input 0)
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

def totalSteps (b : Buffers) (x : Input) (os : OS) :=
  openLog b os x ++ (outerSteps b x os (next x 0) ++ finishLog b)

theorem total (e : Loaded load a) :
    ∃ t, Completed (machine os) a t (totalSteps a.b a.input os) := by
  obtain ⟨s,r,h⟩ := openWrapper e
  obtain ⟨⟨u,q,c⟩,bound⟩ := runOuter e h
  obtain ⟨t,k,d,v,w,z⟩ := finishResult e c
  refine ⟨t,.append r (.append q k),?_,⟨d.status,v,w,z⟩,?_,d.abi,?_⟩
  · exact congrArg some d.pc
  · exact d.frame.outside
  · have := openBound a.b os a.input
    have := finishBound a.b
    simp only [totalSteps,cost_append,budget]
    omega

theorem verified (os : OS) : Equal (requirements (machine os)) := by
  apply Registered.implements (m := (machine os))
    (fun a es => es = totalSteps a.b a.input os) deterministic
  · intro l a h
    exact ⟨h.geometry,h.source⟩
  · intro l a h
    obtain ⟨t,ok⟩ := total h
    exact ⟨t,_,ok,rfl⟩
  · intro l a es l' d fs _ _ x y pub
    have eq : a.b = d.b ∧ a.input = d.input := pub
    change es = totalSteps a.b a.input os at x
    change fs = totalSteps d.b d.input os at y
    rw [x,y,eq.1,eq.2]

theorem linux_equal : LinuxExpected := verified .linux
theorem windows_equal : WindowsExpected := verified .windows
theorem macos_equal : MacosExpected := verified .macos
end Quic.CertExts.ARM64
