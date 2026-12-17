import Proofs.QuicShellClockARM64Mac
import Proofs.QuicShellTimeChild

namespace Quic.ShellTime.ARM64
open Quic.Baseline
open Quic.StreamAdvance.ARM64 (MemoryFrame)
open Quic.HeapFree.Registered (inside Event)
open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.Put24.Contract (Load Profile)
open Arm64

open ClockProof (engine model)
variable {os : OS} {l : Load (profile os)} {p : Key} {s t u : State} {es : List Action}
  {m z : Memory} {n k i : Nat}
set_option maxHeartbeats 3000000
set_option maxRecDepth 24000
set_option linter.unusedSimpArgs false


theorem transferExecutable {base : Address} {bs : List UInt8}
    (fr : Before .windows p m z) (img : Executable m base bs)
    (valid : (Region.mk base bs.length).Valid)
    (away : ∀ v, (Region.mk base bs.length).Contains v →
      ¬ (p.stack .clock .windowsArm).Contains v) :
    Quic.Winsock.ARM64.Executable z base bs := by
  change Executable z base bs
  intro i
  have fit : 4*i.val+4 ≤ bs.length := by
    have hi := i.isLt
    simp only [words,List.length_map,List.length_range] at hi
    omega
  have room := inside_offset valid (d := 4*i.val) fit (by decide)
  obtain ⟨align,exec,eq⟩ := img i
  exact ⟨align,(MemoryFrame.executable fr _ _).trans exec,
    (MemoryFrame.read32 fr _ (fun _ hj => away _ (offset_in valid room hj))).trans eq⟩

theorem loadCounter {l cl : Load .windowsArm} (e : Loaded .clock .windows l p s)
    (bind : CounterImage .arm .clock p cl s.mem.read8)
    (fr : Before .windows p s.mem t.mem)
    (sp : t.sp = (p.child .clock .arm).sp) (live : t.status = .Running)
    (atPC : t.pc = (p.child .clock .arm).entry)
    (ret : reg t 30 = (p.child .clock .arm).ret) (arg : reg t 0 = p.arg) :
    ShellNow.ARM64.Loaded cl (p.child .clock .arm) t := by
  have ce := e.counter rfl
  have slots (q) : t.mem.read64 ((p.child .clock .arm).slot q) =
      (p.child .clock .arm).api q := by
    refine (MemoryFrame.read64 fr _ ?_).trans (ce.binding q)
    intro j hj
    exact bind.slots q _ (offset_in (bind.geometry.slot q)
      (show inside ((p.child .clock .arm).slotRegion q) ((p.child .clock .arm).slot q) 8 from
        ⟨Nat.le_refl _,Nat.le_refl _⟩) hj)
  refine ⟨bind.geometry,bind.move e.geometry e.linked fr.outside,sp,live,atPC,
    ret,ce.retAligned,ce.apiAligned,?_,?_,slots,fun q => fr.readable _ _ (ce.slot q),arg,?_,?_,?_⟩
  · exact transferExecutable fr ce.program bind.geometry.code (fun v h => bind.code v (.inl h))
  · intro q
    exact transferExecutable fr (ce.stub q) (bind.geometry.stub q)
      (fun v h => bind.code v (.inr ⟨q,h⟩))
  · exact (MemoryFrame.writeable fr _ _).trans (e.contextWrite rfl p.arg 8
      ⟨Nat.le_refl _,Nat.add_le_add_left (by decide : 8 ≤ 48) _⟩)
  · exact fun v n hit => fr.readable _ _ (e.stackRead v n (childStack e.geometry bind.depth hit))
  · exact fun v n hit => (MemoryFrame.writeable fr _ _).trans
      (e.stackWrite v n (childStack e.geometry bind.depth hit))

end Quic.ShellTime.ARM64
