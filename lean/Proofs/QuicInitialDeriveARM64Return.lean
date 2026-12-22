import Proofs.QuicInitialDeriveARM64Gate
import Proofs.QuicInstallKeysARM64Bridge
import Proofs.QuicDeriveSecretARM64Bridge

namespace Quic.InitialDerive.ARM64
open Quic.HkdfExtract (atByte within plus Stack Delta inside)
open Quic.Random (offset)
open Arm64 Quic.Baseline Quic.TlsHash.ARM64
open Quic.HeapFree.Registered (Event)
open Quic.TPWrite.ARM64.Access (Retained keep store64 store8)

set_option maxRecDepth 24000
set_option maxHeartbeats 2400000

variable {os : OS} {base : Address} {s t u : State} {a : Address} {m : Memory} {i j k : Nat}

open Quic.MessageHash.ARM64 (writable)
variable {n ret : Nat} {src : Address} {l : Memory}



open Quic.ExpandLabel (collect collect_eq)
variable {done : List UInt8} {side : Side} {ra start : Nat} {target : Address}


theorem safeSaved (e : Entry os base s) (p : Address) (hp : protectedAt s p) :
    (p.toNat < s.sp.toNat-1904 ∨ s.sp.toNat-112 ≤ p.toNat) ∧ ¬within (pointers base s).dst 96 p := by
  have := e.room
  rcases hp with free|saved
  · have off := free.1
    unfold stackFree at off
    exact ⟨by omega,free.2⟩
  · exact ⟨.inr saved.1,fun h => e.buffers.output.apart _ h (by rw [within,e.low];omega)⟩

theorem ForExpand.finish (r : ForExpand base s t side ra done) (e : Entry os base s)
    (le : done.length ≤ 96) {log}
    (l : Quic.ExpandLabel.ARM64.Entry os (expandPC base) t)
    (run : Quic.ExpandLabel.ARM64.RunTo os (expandPC base) t u log)
    (h : Quic.ExpandLabel.ARM64.Stable t u.mem) :
    Phase base s u ra done ∧ keyAt base s u side := by
  obtain ⟨_,_,_,_,_,⟨sp,pc,live,ret,regs,post⟩,_⟩ := run
  rw [r.low,r.args] at post
  have layout := armLayout e.stack
  obtain ⟨prog,seed,key⟩ := r.progress.expand e.buffers le layout.workspace
    layout.nested (layout.early (by decide) (by decide)) r.seed e.literal post
  refine ⟨⟨pc.trans r.link,live,sp.trans r.sp,(regs ⟨1,by decide⟩).trans r.dst,
    ⟨r.stable.keep.trans h.keep,?_⟩,prog,seed⟩,key⟩
  intro p hp
  have := e.room
  have away := (safeSaved e p hp).1
  refine Eq.trans (h.clearRead l ⟨?_,?_⟩) (r.stable.frame p hp)
  · unfold Quic.ExpandLabel.ARM64.stackFree
    rw [r.sp,workNat e];omega
  · have dst : reg t 6 = spot s 1632 := congrArg Quic.ExpandLabel.Args.dst r.args
    have size : reg t 5 = 32 := congrArg Quic.ExpandLabel.Args.length r.args
    change ¬within (reg t 6) (reg t 5).toNat p
    rw [dst,size]
    change ¬within (atByte (bottom s) 1632) 32 p
    rw [within,e.stack.index (by decide),e.low];omega

theorem ForDerive.finish (r : ForDerive base s t side ra done) (e : Entry os base s)
    (pos : done.length = side.start) {log}
    (run : Quic.DeriveKeys.ARM64.RunTo os (derivePC base) t u log)
    (keep : Retained t.mem u.mem)
    (cells : ∀ a, Quic.DeriveKeys.ARM64.clear t a → u.mem.cells a = t.mem.cells a) :
    Phase base s u ra (done ++ keys (input (pointers base s) (count s) s.mem.read8) side) ∧
    reg u 0 = atByte (reg s 0) side.start + 48 := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,live,pc,sp,ret,regs,post⟩ := run
  rw [r.low,r.args] at post
  have layout := armLayout e.stack
  obtain ⟨prog,seed⟩ := r.progress.derive e.buffers pos layout.workspace (by decide)
    (layout.late (by decide) (by decide)) r.seed r.key post
  have dst : reg t 1 = atByte (pointers base s).dst side.start := congrArg Quic.DeriveKeys.Args.dst r.args
  refine ⟨⟨pc.trans r.link,live,sp.trans r.sp,(regs ⟨1,by decide⟩).trans r.dst,
    ⟨r.stable.keep.trans keep,?_⟩,prog,seed⟩,?_⟩
  · intro p hp
    obtain ⟨off,sep⟩ := safeSaved e p hp
    refine Eq.trans (cells p ⟨?_,?_⟩) (r.stable.frame p hp)
    · unfold Quic.DeriveKeys.ARM64.free
      rw [r.sp,workNat e];have := e.room;omega
    · change ¬within (reg t 1) 48 p
      rw [dst];exact fun h => sep (e.buffers.half h)
  · change reg u 0 = reg t 1 + 48 at ret
    rw [ret,dst];rfl

#print axioms ForExpand.finish
#print axioms ForDerive.finish
end Quic.InitialDerive.ARM64
