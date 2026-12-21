import Proofs.QuicOnAckX86PrepareGrowth
import Proofs.QuicOnAckX86GrowthUnique
import Proofs.QuicOnAckGrowthLink
import Proofs.QuicOnAckX86Launch

namespace Quic.OnAck.X86_64
open X86
open Quic.Baseline Quic.OnAck.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc (Bytes)

set_option maxRecDepth 50000
set_option maxHeartbeats 6000000

variable {os : OS} {l : Load os.profile} {a : Invocation os}

variable {s : Cpu}
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_in)
open Quic.StreamFree.Registered (subvalid subinside submem)
variable {m : Bytes}

variable {slots : List (Nat × Address)} {row : Receipt} {q : Request}

def growthText (b : Buffers) : Region := ⟨b.child .growth,108⟩

structure GrowthImage {os : OS} (a : Invocation os) : Prop where
  valid : (growthText a.b).Valid
  fixed : ∀ v, (growthText a.b).Contains v → untouched os.profile a.b v
  gate : Quic.StreamFree.Registered.readsImage a.initial.mem.read (a.b.child .growth) CCAckedRFC.X86_64.gate
  body : Quic.StreamFree.Registered.readsImage a.initial.mem.read (CCAckedRFC.X86_64.bodyBase (a.b.child .growth)) CCAcked.X86_64.bytes
  executable : ∀ v, (growthText a.b).Contains v → a.executable v ∧ canonical v = true

def growthOS : OS → CCAckedRFC.X86_64.OS
  | .linux => .linux
  | .macos => .macos
  | .windows => .windows

def growthLoad {os : OS} (l : Load os.profile) : Load (growthOS os).profile := by
  cases os <;> exact l

structure AtGrowth (a : Invocation os) (m : Bytes) (slots : List (Nat × Address)) (row : Receipt)
    (s : Cpu) : Prop extends Launched a m (growthSlots os.profile row slots) .grow s where
  args : GrowthRegs a s

theorem enterGrowth (e : Loaded l a) (z : GrowthImage a) (h : Active a q s (callOffset .grow))
    (bank : Installed os.profile a.b m (bytes s.mem) (growthSlots os.profile row slots))
    (args : GrowthRegs a s) :
    let t := invoke a.b .grow s
    Path engine os.profile a.b [callEvent os.profile a.b .grow] s t ∧ AtGrowth a m slots row t := by
  intro t
  have can : canonical (a.b.child Call.grow.kind) = true := by
    exact (z.executable _ (by
      change (a.b.child .growth).toNat ≤ _ ∧ _ < (a.b.child .growth).toNat+108
      exact ⟨Nat.le_refl _,Nat.lt_add_of_pos_right (by decide)⟩)).2
  have start := launch .grow e h bank can
  exact ⟨start.1,start.2,⟨args.conn,args.sent,args.size,args.flag⟩⟩

open Quic.StreamFree.Registered (readsImage)

theorem AtGrowth.linked (h : AtGrowth a m slots row s) (e : Loaded l a) :
    CCAckedRFC.Registered.LinkedCall os.profile (a.calls (Call.grow.index os.profile)) s.mem.read (growthPtr a.b) := by
  have im : readsImage s.mem.read a.b.entry (fetchImage os.profile) := by
    rw [show fetchImage os.profile = x86Image by cases os <;> rfl]
    exact (h.frame.text e).wrapper
  exact growthLinked e.geometry e.incoming.1 e.located e.link im

end Quic.OnAck.X86_64
