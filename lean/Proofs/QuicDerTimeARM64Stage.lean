import Expected.QuicDerTimeARM64Machine
import Proofs.QuicDerTimeARM64Children
import Proofs.QuicDerTimeGrants

namespace Quic.DerTime.ARM64
open Arm64
open Quic.Baseline
open Quic.HeapFree.Registered (inside)
open Quic.Put24.Contract (Load Profile)
open Quic.DerTime.Registered

variable {os : OS} {a : Invocation os} {l : Load os.profile} {s : State} {i : Nat} {bs : List UInt8}

structure Staged (a : Invocation os) (s : State) (i : Nat) (bs : List UInt8) : Prop where
  pc : s.pc = a.b.digitsEntry
  stack : s.sp = a.b.childSP os.profile
  link : s.readReg64 .lr = a.b.resume os.profile
  live : s.status = .Running
  span : Quic.DerDigits.ARM64.input s = a.b.stage os.profile + 8
  count : Quic.DerDigits.ARM64.count s = a.b.stage os.profile
  dest : Quic.DerDigits.ARM64.output s = a.b.field os.profile i
  extent : (s.mem.read64 (a.b.stage os.profile)).toNat = bs.length
  content : DerDigits.slice s.mem.read8 (a.b.stage os.profile + 8) bs.length = bs
  text : Text a s.mem
  read : ∀ v n, inside (a.b.stack os.profile) v n → s.mem.canRead v n = true
  write : ∀ v n, inside (a.b.scratch os.profile) v n → s.mem.canWrite v n = true

theorem stagedEntry (e : Loaded l a) (hi : i < 6) (len : bs.length ≤ 4) (h : Staged a s i bs) :
    Quic.DerDigits.ARM64.key (os := os) a.callee s = fieldKey os.profile a.b i bs ∧
    Quic.DerDigits.ARM64.Loaded os a.callee s := by
  have r := e.link
  have g := e.geometry
  have key : Quic.DerDigits.ARM64.key (os := os) a.callee s = fieldKey os.profile a.b i bs := by
    unfold Quic.DerDigits.ARM64.key fieldKey
    rw [←r.child,h.span,h.count,h.dest,h.stack,r.resume,h.extent,h.content]
  refine ⟨key,?_⟩
  have resume := h.text.wrapper ⟨44,by decide +kernel⟩
  have pc : s.pc = a.callee.actualEntry := h.pc.trans r.child
  refine ⟨r.identity.1,r.identity.2,?_,pc,h.live,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [key]; exact g.fieldCall hi bs len
  · rw [←r.child]; exact h.text.parser
  · rw [h.count]; exact h.read _ _ g.countInside
  · rw [key]; exact g.spanBorrow hi len (fun v hv => h.read v 1 hv)
  · rw [h.dest]; exact h.write _ _ (g.fieldWrite hi)
  · rw [h.stack]; cases os <;> exact g.facts.aligned
  · rw [h.link,r.resume]
  · rw [r.resume]; cases os <;> exact resume.1
  · rw [r.resume]; cases os <;> exact resume.2.1
  · rw [r.resume,←r.child]; cases os <;> exact g.resumeOutside

end Quic.DerTime.ARM64
