import Proofs.QuicRecvPNX86CalleeSteps

namespace Quic.RecvPN.X86_64

open X86 Quic.Baseline
open Quic.Put24.Contract (Load)
open Linked (addr)

set_option maxRecDepth 12000

theorem codeImageStable {s t : Cpu} {i : Instr} {base : Address} {code : Linked.Code}
    (eq : t = step i s) (img : HasImage s.mem base code.bytes)
    (live : s.ms = none) (scalar : LeafScalar i)
    (apart : ∀ a, (observe i s).write = some (a, 8) →
      ∀ k < code.bytes.length, ∀ j < 8, addr base k ≠ addr a j) :
    HasImage t.mem base code.bytes := by
  rw [eq]
  rcases leafEffect live scalar with same | ⟨p, v, event, write⟩
  · rwa [same]
  · rw [write]
    intro k hk
    rw [← img k hk]
    apply writeNOutside
    exact apart p event k hk

theorem zeroAddress (w : Address) : addr w 0 = w := by simp [addr]

namespace Insert
open Quic.RangeInsert.X86_64

theorem legacyFetch {base : Address} {s : Cpu} {off : Nat}
    (img : Quic.RecvPN.X86_64.HasImage s.mem base Linked.insertX86.bytes)
    (pc : s.rip = Linked.addr base off) (bound : off < 2^64) :
    Quic.RangeInsert.X86_64.fetch base s = insertDecode (Linked.insertX86.bytes.drop off) := by
  have full := liveSlice s.mem base Linked.insertX86.bytes img (off := 0)
    (n := Linked.insertX86.bytes.length) (by simp)
  rw [zeroAddress, List.drop_zero, List.take_length] at full
  unfold Quic.RangeInsert.X86_64.fetch
  rw [pc, relativeAt base bound]
  change insertDecode ((liveBytes s.mem base Linked.insertX86.bytes.length).drop off) = _
  rw [full]

theorem rebind {os : OS} {l : Load os.profile} {g : Guest} (loaded : Loaded os l g)
    {s t : Cpu} {es : List Event} (run : Traced (Linked.insertEntry l) es s t)
    (img : Quic.RecvPN.X86_64.HasImage s.mem (Linked.insertEntry l) Linked.insertX86.bytes)
    (tags : ∀ e ∈ es, Tagged (Linked.insertEntry l) e)
    (apart : ∀ e ∈ es, ∀ a, (traceAccess (Linked.insertEntry l) e).write = some (a, 8) →
      ∀ k < Linked.insertX86.bytes.length, ∀ j < 8, Linked.addr (Linked.insertEntry l) k ≠ Linked.addr a j)
    {P : Mem → Prop} (inv : P s.mem)
    (keeps : ∀ e ∈ es, ∀ a, (traceAccess (Linked.insertEntry l) e).write = some (a, 8) →
      ∀ m v, P m → P (m.writeSize .q a v)) :
    Fragment l s (es.map (traceAccess (Linked.insertEntry l))) [] t ∧
      Quic.RecvPN.X86_64.HasImage t.mem (Linked.insertEntry l) Linked.insertX86.bytes ∧ P t.mem := by
  induction run with
  | nil => exact ⟨Fragment.done _, img, inv⟩
  | @next q t i old e es pc seen live fetch tail ih =>
    let base := Linked.insertEntry l
    obtain ⟨off, site, wherePC, tagged⟩ := tags e List.mem_cons_self
    have bound : off < 2^64 := Nat.lt_of_lt_of_le (insertBelow site) (by decide)
    have address : q.rip = Linked.addr base off := by rw [← wherePC, ← seen]; exact pc
    have now := normalized pc seen wherePC bound tagged
    rw [legacyFetch img address bound] at fetch
    obtain ⟨fetched, nonreturn⟩ := insertFetched loaded site address img fetch
    obtain ⟨allowed, event⟩ := scalar site fetch base q address
    rw [now] at event
    have retained := codeImageStable rfl img live allowed (by rw [event]; exact apart e List.mem_cons_self)
    have updated : P (step i q).mem := by
      rcases leafEffect live allowed with unchanged | ⟨a, v, store, changed⟩
      · rwa [unchanged]
      · rw [event] at store
        rw [changed]
        exact keeps e List.mem_cons_self a store _ v inv
    obtain ⟨rest, final, invariant⟩ := ih retained (fun e h => tags e (List.mem_cons_of_mem _ h))
      (fun e h => apart e (List.mem_cons_of_mem _ h)) updated
      (fun e h => keeps e (List.mem_cons_of_mem _ h))
    have step := Fragment.next live nonreturn fetched rest
    rw [event, leafNoCall allowed, List.nil_append] at step
    exact ⟨step, final, invariant⟩

end Insert

namespace Remove
open Quic.RangeRemove.X86_64

theorem legacyFetch {base : Address} {s : Cpu} {off : Nat}
    (img : Quic.RecvPN.X86_64.HasImage s.mem base Linked.removeX86.bytes)
    (pc : s.rip = Linked.addr base off) (bound : off < 2^64) :
    Quic.RangeRemove.X86_64.fetch base s = removeDecode (Linked.removeX86.bytes.drop off) := by
  have full := liveSlice s.mem base Linked.removeX86.bytes img (off := 0)
    (n := Linked.removeX86.bytes.length) (by simp)
  rw [zeroAddress, List.drop_zero, List.take_length] at full
  unfold Quic.RangeRemove.X86_64.fetch
  rw [pc, relativeAt base bound]
  change removeDecode ((liveBytes s.mem base Linked.removeX86.bytes.length).drop off) = _
  rw [full]

theorem rebind {os : OS} {l : Load os.profile} {g : Guest} (loaded : Loaded os l g)
    {s t : Cpu} {es : List Event} (run : Traced (Linked.removeEntry l) es s t)
    (img : Quic.RecvPN.X86_64.HasImage s.mem (Linked.removeEntry l) Linked.removeX86.bytes)
    (tags : ∀ e ∈ es, Tagged (Linked.removeEntry l) e)
    (apart : ∀ e ∈ es, ∀ a, (traceAccess (Linked.removeEntry l) e).write = some (a, 8) →
      ∀ k < Linked.removeX86.bytes.length, ∀ j < 8, Linked.addr (Linked.removeEntry l) k ≠ Linked.addr a j)
    {P : Mem → Prop} (inv : P s.mem)
    (keeps : ∀ e ∈ es, ∀ a, (traceAccess (Linked.removeEntry l) e).write = some (a, 8) →
      ∀ m v, P m → P (m.writeSize .q a v)) :
    Fragment l s (es.map (traceAccess (Linked.removeEntry l))) [] t ∧
      Quic.RecvPN.X86_64.HasImage t.mem (Linked.removeEntry l) Linked.removeX86.bytes ∧ P t.mem := by
  induction run with
  | nil => exact ⟨Fragment.done _, img, inv⟩
  | @next q t i old e es pc seen live fetch tail ih =>
    let base := Linked.removeEntry l
    obtain ⟨off, site, wherePC, tagged⟩ := tags e List.mem_cons_self
    have bound : off < 2^64 := Nat.lt_of_lt_of_le (removeBelow site) (by decide)
    have address : q.rip = Linked.addr base off := by rw [← wherePC, ← seen]; exact pc
    have now := normalized pc seen wherePC bound tagged
    rw [legacyFetch img address bound] at fetch
    obtain ⟨fetched, nonreturn⟩ := removeFetched loaded site address img fetch
    obtain ⟨allowed, event⟩ := scalar site fetch base q address
    rw [now] at event
    have retained := codeImageStable rfl img live allowed (by rw [event]; exact apart e List.mem_cons_self)
    have updated : P (step i q).mem := by
      rcases leafEffect live allowed with unchanged | ⟨a, v, store, changed⟩
      · rwa [unchanged]
      · rw [event] at store
        rw [changed]
        exact keeps e List.mem_cons_self a store _ v inv
    obtain ⟨rest, final, invariant⟩ := ih retained (fun e h => tags e (List.mem_cons_of_mem _ h))
      (fun e h => apart e (List.mem_cons_of_mem _ h)) updated
      (fun e h => keeps e (List.mem_cons_of_mem _ h))
    have step := Fragment.next live nonreturn fetched rest
    rw [event, leafNoCall allowed, List.nil_append] at step
    exact ⟨step, final, invariant⟩

end Remove

end Quic.RecvPN.X86_64
