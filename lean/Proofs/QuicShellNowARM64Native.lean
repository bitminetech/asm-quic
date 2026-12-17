import Proofs.QuicWinsockARM64Native
import Proofs.QuicShellNowARM64Scalar

namespace Quic.ShellNow.ARM64
open Quic.Baseline
open Quic.Winsock (plus reads)
open Quic.Winsock.ARM64 (observe words Executable reg Preserved ABI)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.StreamAdvance.ARM64 (MemoryFrame)
open Quic.Put24.Contract (Load)
open Arm64

set_option maxRecDepth 32000
set_option maxHeartbeats 4500000

variable {l : Load .windowsArm} {p : Key} {s t u : State} {es : List Event}

theorem congrStep {v : State} {ev obs : Event}
    (path : Segment (engine p) p t (obs :: es) v)
    (eq : obs = ev) : Segment (engine p) p t (ev :: es) v := eq ▸ path

theorem alignedFrame (g : Geometry .arm p) :
    (p.frame .arm).toNat % 16 = 0 := by
  rw [g.frame_nat]
  have lo := g.low
  have al : p.sp.toNat % 16 = 0 := g.align
  simp only [frameSize] at * <;> omega

theorem replyFrame {c : Address} {q : Query} (r : Reply q p u c t) : Frame p u.mem t.mem :=
  ⟨fun v h => r.outside v (fun h' => h (.inl h'.1)),fun v => congrFun r.perm v,r.readable⟩

theorem bufferRoom (q : Query) (g : Geometry .arm p) :
    inside (p.stack .arm) (buffer q p) 8 := by
  cases q
  · simpa [buffer,plus] using g.room 0 8 (by decide) (by decide)
  · exact g.room 8 8 (by decide) (by decide)

theorem possible (q : Query) (g : Geometry .arm p) (u : State) (n : Native q p u)
    (value : Address) : ∃ v, Reply q p u value v := by
  have eq : reg u 0 = buffer q p := n.2.2.2.2.1
  have room := bufferRoom q g
  have valid : (Region.mk (buffer q p) 8).Valid := by
    have h := room.2
    have h' := g.stackValid
    unfold Region.Valid at *
    simp only
    omega
  have fr : MemoryFrame (area q p) u.mem (u.mem.write64 (reg u 0) value) := by
    apply MemoryFrame.word
    intro i hi
    rw [eq]
    exact ⟨offset_in g.stackValid room hi,.inr (offset_in valid
      (show inside ⟨buffer q p,8⟩ (buffer q p) 8 from ⟨Nat.le_refl _,Nat.le_refl _⟩) hi)⟩
  refine ⟨{u with
      regs := u.regs.write 0 1, pc := reg u 30, status := .Running,
      mem := u.mem.write64 (reg u 0) value},
    rfl,rfl,rfl,⟨?_,fun _ _ _ => rfl,rfl⟩,?_,Quic.StreamCredit.ARM64.read64_write64 _ _ _,
    fr.outside,funext fr.perm,fr.readable⟩
  · intro j h _
    have ne : j ≠ 0#5 := by intro he;subst j;contradiction
    simp [reg,RegFile.write,RegFile.read,ne]
  · simp [reg,RegFile.write,RegFile.read]

open Quic.Winsock.ARM64 (page)

theorem thunkAddress (q : Query) (e : Loaded l p s) :
    (p.stub q &&& 0xfffffffffffff000#64)+4096+
      (if q = .counter then 3000 else 3008) = p.slot q := by
  have al : l.slide.toNat % 4096 = 0 := l.pageSlide
  have al' : (0x14001d000#64 + l.slide).toNat % 4096 = 0 := by
    rw [BitVec.toNat_add,Nat.mod_mod_of_dvd _ (by decide : 4096 ∣ 2^64)]
    change (5368827904+l.slide.toNat)%4096 = 0
    omega
  rw [e.linked.stub,e.linked.slot]
  cases q
  · change ((0x14001dcc8#64+l.slide) &&& _) + 4096 + 3000 = 0x14001ebb8#64+l.slide
    rw [show 0x14001dcc8#64+l.slide = (0x14001d000#64+l.slide)+0xcc8 by bv_omega,
      page _ _ (by decide) al']
    bv_omega
  · change ((0x14001dcd4#64+l.slide) &&& _) + 4096 + 3008 = 0x14001ebc0#64+l.slide
    rw [show 0x14001dcd4#64+l.slide = (0x14001d000#64+l.slide)+0xcd4 by bv_omega,
      page _ _ (by decide) al']
    bv_omega


end Quic.ShellNow.ARM64
