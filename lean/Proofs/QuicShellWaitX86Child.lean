import Proofs.QuicShellWaitX86Possible
import Proofs.QuicShellTimeChild

namespace Quic.ShellTime.X86_64.WaitProof
open Quic.Baseline
open Quic.StreamAdvance.X86_64 (MemoryFrame)
open Quic.HeapFree.Registered (inside Event)
open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.Put24.Contract (Load Profile)
open X86


variable {os : OS} {l : Load (profile os)} {p : Key} {s t u : Cpu} {es : List Action}
  {m z : Mem} {n k i : Nat}
set_option maxHeartbeats 3000000
set_option maxRecDepth 24000
set_option linter.unusedSimpArgs false


theorem callWrite (g : Geometry .wait (profile os) p) (foreign : os ≠ .linux)
    (m : Mem) (v : Word) :
    MemoryFrame (area os p) m (m.writeSize .q (p.frame .wait (profile os)-8) v) := by
  apply MemoryFrame.word
  intro j hj
  have stack : (profile os).stack = 8 := by cases os <;> rfl
  refine ⟨foreign,offset_in g.stackValid (g.callSlot stack) hj,?_⟩
  have low := g.low
  have fn := g.frame_nat
  have sub := sub_fit (p.frame .wait (profile os)) (d := 8) (by omega)
  change (p.frame .wait (profile os) - 8).toNat = _ at sub
  rw [BitVec.toNat_add,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (show j < 2^64 by omega),
    Nat.mod_eq_of_lt (by omega)]
  omega


theorem loadCounter {l cl : Load .windowsX86} (e : Loaded .wait .windows l p s)
    (bind : CounterImage .x86 .wait p cl s.mem.read)
    (fr : Before .windows p s.mem t.mem)
    (sp : t.regs.rsp = (p.child .wait .x86).sp) (live : t.ms = none) (df : t.flags.df = false)
    (atPC : t.rip = (p.child .wait .x86).entry)
    (ret : t.mem.readSize .q (p.child .wait .x86).sp = (p.child .wait .x86).ret) (arg : t.regs.rdi = plus (p.frame .wait .windowsX86) 48) :
    ShellNow.X86_64.Loaded cl (p.child .wait .x86) t := by
  have ce := e.counter rfl
  have slots (q) : t.mem.readSize .q ((p.child .wait .x86).slot q) =
      (p.child .wait .x86).api q := by
    refine (MemoryFrame.read64 fr _ ?_).trans (ce.binding q)
    intro j hj
    exact bind.slots q _ (offset_in (bind.geometry.slot q)
      (show inside ((p.child .wait .x86).slotRegion q) ((p.child .wait .x86).slot q) 8 from
        ⟨Nat.le_refl _,Nat.le_refl _⟩) hj)
  refine ⟨bind.geometry,bind.move e.geometry e.linked fr,sp,live,atPC,
    df,ret,slots,ce.canonicalReturn,ce.canonicalApi,ce.canonicalCode,?_,arg⟩
  intro v hit
  rcases hit with stack | saved | ⟨q,slot⟩ | out
  · exact e.canonicalData v (.inl (childBelow e.geometry bind.depth stack).1)
  · apply e.canonicalData v
    left
    have call := e.geometry.callSlot rfl
    change (p.frame .wait .windowsX86-8).toNat ≤ v.toNat ∧
      v.toNat < (p.frame .wait .windowsX86-8).toNat+8 at saved
    exact ⟨Nat.le_trans call.1 saved.1,Nat.lt_of_lt_of_le saved.2 call.2⟩
  · exact ce.canonicalSlot q v slot
  · have room := e.geometry.room 48 8 (by decide) (by decide)
    exact e.canonicalData v (.inl ⟨Nat.le_trans room.1 out.1,Nat.lt_of_lt_of_le out.2 room.2⟩)

end Quic.ShellTime.X86_64.WaitProof
