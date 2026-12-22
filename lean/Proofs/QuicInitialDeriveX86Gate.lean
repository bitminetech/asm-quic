import Proofs.QuicInitialDeriveWindow
import Proofs.QuicInitialDeriveX86Issued

namespace Quic.InitialDerive.X86_64
open X86 Quic.TlsHash.X86_64
open Quic.HeapFree.Registered (Event)
open Quic.InitialDerive.Registered
open Quic.HkdfExtract (atByte within Delta inside plus)

set_option maxRecDepth 24000
set_option maxHeartbeats 2400000
attribute [local irreducible] x86Image x86Sites Crypto.X86_64.image

variable {os : OS} {w : Bool} {base : Val} {s t u : Cpu} {a : Val} {m : Mem} {i j k : Nat}
variable {n ret : Nat} {v src : Val} {l : Mem}



open Quic.ExpandLabel (collect collect_eq)
variable {done : List UInt8} {side : Side} {ra start : Nat} {target : Val}


theorem Issued.top (r : Issued base s t ra done) (e : Entry os base s) :
    t.regs.rsp.toNat = s.regs.rsp.toNat - 400 := by
  have := e.stackLower
  rw [r.sp,spot,e.stack.index (by decide),e.low];omega

theorem Issued.canonicalRet (r : Issued base s t ra done) (e : Entry os base s) (hi : ra < 429) :
    canonical (t.mem.readSize .q t.regs.rsp) = true := by
  rw [r.link];exact e.codeValid _ hi

theorem ForExpand.low (r : ForExpand base s t side ra done) :
    Quic.ExpandLabel.X86_64.bottom t = spot s 96 := by
  rw [Quic.ExpandLabel.X86_64.bottom,r.sp]
  unfold spot atByte;bv_omega

theorem ForExpand.entry (r : ForExpand base s t side ra done) (e : Entry os base s)
    (g : Grants os base s) (hi : ra < 429) :
    Quic.ExpandLabel.X86_64.Entry os (expandPC base) t := by
  have h := g.expand t (r.available e) side r.args
  have lo := e.stackLower
  have top := e.stackUpper
  have eq := r.top e
  refine ⟨r.pc,r.live,r.df,h.codeEnd,h.code,h.codeSeparate,h.codeValid,r.canonicalRet e hi,
    by omega,by omega,h.area,?_,h.secretValid,h.labelValid,h.contextValid,h.dstValid,h.copyEnd,
    h.copyLoaded,h.copySeparate,h.bodiesFree,h.shaFree,h.crypto⟩
  rw [r.low,r.args]
  exact (x86Layout e.stack).expandArgs e.buffers side

theorem ForDerive.low (r : ForDerive base s t side ra done) :
    Quic.DeriveKeys.X86_64.bottom t = bottom s := by
  rw [Quic.DeriveKeys.X86_64.bottom,r.sp]
  unfold spot atByte;bv_omega

theorem ForDerive.entry (r : ForDerive base s t side ra done) (e : Entry os base s)
    (g : Grants os base s) (hi : ra < 429) (le : done.length ≤ 96) :
    Quic.DeriveKeys.X86_64.Entry (derivePC base) t ∧ Quic.DeriveKeys.X86_64.Grants os (derivePC base) t := by
  obtain ⟨image,rights⟩ := g.derive t (r.available e) side r.args
  have lo := e.stackLower
  have top := e.stackUpper
  have eq := r.top e
  have sub (a : Val) (sep : stackFree s a) : Quic.DeriveKeys.X86_64.stackFree t a := by
    unfold Quic.DeriveKeys.X86_64.stackFree stackFree outside at *
    omega
  refine ⟨⟨r.pc,r.live,r.df,g.childEnd,image,?_,fun i fit => (g.childFree i fit).2,r.canonicalRet e hi,
    by omega,by omega,?_,fun a h => e.stackValid a (fun x => h (sub a x)),?_,?_,?_⟩,rights⟩
  · intro i fit
    have sep := (g.childFree i fit).1
    have dst : t.regs.rsi = atByte (pointers base s).dst side.start := congrArg Quic.DeriveKeys.Args.dst r.args
    rw [dst]
    exact ⟨sub _ sep.1,fun hit => sep.2 (e.buffers.half hit)⟩
  · rw [r.sp];exact e.stack.mod16 (by decide)
  · rw [r.low,r.args];exact (x86Layout e.stack).deriveArgs e.buffers side
  · rw [r.args];exact packetLabels (r.progress.pool e.buffers le e.literal)
  · rw [Quic.DeriveKeys.X86_64.expandPC,derivePC,BitVec.sub_sub]
    exact g.expandValid

#print axioms ForExpand.entry
#print axioms ForDerive.entry
end Quic.InitialDerive.X86_64
