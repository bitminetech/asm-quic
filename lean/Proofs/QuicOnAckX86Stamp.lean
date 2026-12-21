import Proofs.QuicOnAckX86Fresh

namespace Quic.OnAck.X86_64
open X86
open Quic.Baseline Quic.OnAck.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc (Bytes)

set_option maxRecDepth 50000
set_option maxHeartbeats 7000000

variable {os : OS} {l : Load os.profile} {a : Invocation os}

open Quic.TPWrite.X86_64 (read_word)
open Quic.StreamFree.Registered (subvalid)

variable {s : Cpu}


open Quic.StreamFree.Registered (wordAt)
variable {q : Request} {k : SpaceID} {m : Bytes}

variable {u : Bytes} {z : Evidence} {v n : Address} {row : Receipt} {rs : List Range}

open Quic.StreamFree.Registered (written subinside)
variable {t : Bytes}

theorem saveTime (g : Geometry os.profile a.b)
    (bank : Installed os.profile a.b u t (localSlots a q k m (z.add 4)))
    (w : Address) :
    Installed os.profile a.b u (written t (cell os.profile a.b 32) w)
      (localSlots a q k m (z.remember w)) := by
  have base : Installed os.profile a.b u t (stageSlots a q k m (z.flags ||| 4)) := by
    cases z with
    | mk flags stamp =>
      cases stamp
      · exact bank
      exact bank.drop
  exact base.push g (i := 32) (w := w)
    (by cases os <;> decide) (by decide) (by simp [stageSlots,saved]) rfl

theorem flagRead {i : Nat} (e : Loaded l a) (h : Sweep a q k m u z s i) :
    s.mem.readSize .q (s.regs.rsp+16) = z.flags := by
  have g := e.geometry
  have hit := g.frameWord (off := 16) (w := 8) (by cases os <;> decide) (by decide)
  erw [h.active.sp,read_word _ _ (subvalid g.scratch hit)]
  exact h.bank.value _ _ (by unfold localSlots;split <;> simp [stageSlots])

theorem saveFlags (g : Geometry os.profile a.b)
    (bank : Installed os.profile a.b u t (localSlots a q k m z))
    (w : Address) :
    Installed os.profile a.b u (written t (cell os.profile a.b 16) (z.flags ||| w))
      (localSlots a q k m (z.add w)) := by
  apply bank.change g (i := 16) (w := z.flags ||| w) (by cases os <;> decide) (by decide) _ rfl
  intro d y mem
  cases z with
  | mk flags stamp =>
    cases stamp <;> simp only [Evidence.add,localSlots,stageSlots,saved,List.mem_cons,
      Prod.mk.injEq,List.not_mem_nil,or_false] at mem ⊢
    · rcases mem with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp
    · rcases mem with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp

theorem flagScope (e : Loaded l a) :
    ∀ op ∈ [(.read,cell os.profile a.b 16,8),(.write,cell os.profile a.b 16,8)],
      Allowed os.profile a.b op := by
  have hit := e.geometry.frameWord (off := 16) (w := 8) (by cases os <;> decide) (by decide)
  exact pairAccess (x := (.read,cell os.profile a.b 16,8)) (y := (.write,cell os.profile a.b 16,8))
    (.inr (.inr (.inr (subinside (Geometry.scratchStack os.profile a.b) hit)))) (.inr hit)

end Quic.OnAck.X86_64
