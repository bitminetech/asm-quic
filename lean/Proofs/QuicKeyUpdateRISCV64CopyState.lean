import Proofs.QuicCopyRISCV64Loop
import Proofs.QuicKeyUpdateRISCV64Restore
import Proofs.RISCV64ResidentWord

noncomputable section
namespace Quic.KeyUpdate.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.TlsHash.RISCV64
open Quic.HeapFree.Registered (Event)
open Quic.HeapFree.RISCV64 (reg StoreGrant patch)
open Quic.KeyUpdate.Registered
open Quic.MessageHash

set_option maxRecDepth 40000
set_option maxHeartbeats 3500000
set_option linter.unusedSimpArgs false

variable {p : Placement} {base a b : Address} {s t u : RAMMachine} {perm : Native.Rights}

open Quic.HkdfExtract (atByte within)
variable {v : RAMMachine}


variable {x y : RAMMachine} {off : Nat}


open Quic.Copy.RISCV64 (EntryInput LoopInput Reachable exitState setPCs advanceRegister)

structure Preserved (s t : RAMMachine) : Prop where
  kept : Kept s t
  init : Native.Initialized s → Native.Initialized t

theorem Preserved.refl (s : RAMMachine) : Preserved s s := ⟨.refl _,id⟩

theorem Preserved.trans (h : Preserved s t) (g : Preserved t u) : Preserved s u :=
  ⟨h.kept.trans g.kept,fun i => g.init (h.init i)⟩

theorem Preserved.assign (h : Preserved s t) (r : Register) (w : RegisterType r) (ok : volatile r = true) :
    Preserved s (put t r w) :=
  ⟨h.kept.trans (frame_put (frame_refl t (fun _ => False)) r w ok).1,
    fun i => Native.initialized_put (h.init i) _ _⟩

theorem Preserved.pcs (h : Preserved s t) (pc : Address) : Preserved s (setPCs t pc) :=
  (h.assign .nextPC pc rfl).assign .PC pc rfl

theorem Preserved.advance (h : Preserved s t) (pc : Address) (r : Register)
    (w : RegisterType r) (ok : volatile r = true) : Preserved s (advanceRegister t pc r w) :=
  ((h.assign .nextPC pc rfl).assign r w ok).assign .PC pc rfl

theorem Preserved.word (h : Preserved s t) (addr val : Address) :
    Preserved s (patchWord t addr val) := by
  apply h.trans
  refine ⟨⟨?_,rfl,rfl,rfl,rfl,.patchWordRAM _ _ _⟩,?_⟩
  · intro r _
    rw [word_regs]
  · intro init r hr hn hs
    rw [word_regs]
    exact init r hr hn hs

theorem Preserved.byte (h : Preserved s t) (addr : Address) (val : BitVec 8) :
    Preserved s (patchRAM t addr val) :=
  h.trans ⟨⟨fun _ _ => rfl,rfl,rfl,rfl,rfl,.patchByte _ _ _⟩,fun init => init⟩

theorem preserveStart (q : EntryInput) (m : LinuxMapping) (f : Address → Address) :
    Preserved q.state (q.start m f).state := by
  have load : Preserved q.state (q.loaded m) :=
    (Preserved.refl _).advance _ .x12 _ rfl
  have mask : Preserved q.state (q.maskState m) := load.advance _ .x13 _ rfl
  have guard : Preserved q.state (q.guardState m) := mask.advance _ .x13 _ rfl
  change Preserved _ (q.initialized m)
  unfold EntryInput.initialized
  split
  · exact (guard.pcs _).advance _ .x14 _ rfl
  · exact guard.pcs _

theorem preserveLoop (q : LoopInput) (m : LinuxMapping) (b : Bool) :
    Preserved q.state (q.loopState m b) := by
  have loaded : Preserved q.state (q.loadState b) := (Preserved.refl _).pcs _
  have store : Preserved q.state (q.storeState m b) := loaded.advance _ .x15 _ rfl
  have dst : Preserved q.state (q.dstState m b) := by
    cases b
    · exact ((store.assign .nextPC _ rfl).byte _ _).assign .PC _ rfl
    · exact ((store.assign .nextPC _ rfl).word _ _).assign .PC _ rfl
  have src : Preserved q.state (q.srcState m b) := dst.advance _ .x10 _ rfl
  have cnt : Preserved q.state (q.countState m b) := src.advance _ .x11 _ rfl
  have jump : Preserved q.state (q.jumpState m b) := cnt.advance _ .x12 _ rfl
  exact jump.pcs _

theorem preserveReach {m : LinuxMapping} {f : Address → Address} {q z : LoopInput} {b c : Bool}
    (h : Reachable m f q b z c) : Preserved q.state z.state := by
  induction h with
  | initial => exact .refl _
  | transfer _ _ ih => exact ih.trans (preserveLoop _ _ _)
  | enterBytes _ _ ih => exact ih.pcs _

theorem preserveExit {m : LinuxMapping} {f : Address → Address} {q : EntryInput} {z : LoopInput}
    (h : Reachable m f (q.start m f) q.eight z false) (target : Address) :
    Preserved q.state (exitState z target) := by
  have k := (preserveStart q m f).trans (preserveReach h)
  exact ((k.pcs _).advance _ .x10 0 rfl).pcs _

#print axioms Quic.Copy.RISCV64.callObservedState
#print axioms preserveExit
end Quic.KeyUpdate.RISCV64
