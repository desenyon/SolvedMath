module
public import C.Census

@[expose] public section
namespace Chir
set_option maxHeartbeats 0
set_option maxRecDepth 12000

theorem range6at0 : scan root 6 0 = (true, 1461501637330902919069378956935020639371963400192) := by
  decide +kernel

theorem range6at64 : scan root 6 64 = (true, -4384504911992708755309245634192345427603458359296) := by
  decide +kernel

theorem range7at0 : scan root 7 0 = (true, -2923003274661805836239866677257324788231494959104) := by
  rw [scan, range6at0, show (0:ℕ) + 2^6 = 64 by decide, range6at64]
  decide

theorem range6at128 : scan root 6 128 = (true, 4384504911992708754141180451699719036457705275392) := by
  decide +kernel

theorem range6at192 : scan root 6 192 = (true, -7307508186654514590117961908937348763300726308864) := by
  decide +kernel

theorem range7at128 : scan root 7 128 = (true, -2923003274661805835976781457237629726843021033472) := by
  rw [scan, range6at128, show (128:ℕ) + 2^6 = 192 by decide, range6at192]
  decide

theorem range8at0 : scan root 8 0 = (true, -5846006549323611672216648134494954515074515992576) := by
  rw [scan, range7at0, show (0:ℕ) + 2^7 = 128 by decide, range7at128]
  decide

theorem range6at256 : scan root 6 256 = (true, 1461501637330902917982155006673464451304016314368) := by
  decide +kernel

theorem range6at320 : scan root 6 320 = (true, -1461501637330902918057075203336412449787252572160) := by
  decide +kernel

theorem range7at256 : scan root 7 256 = (true, -74920196662947998483236257792) := by
  rw [scan, range6at256, show (256:ℕ) + 2^6 = 320 by decide, range6at320]
  decide

theorem range6at384 : scan root 6 384 = (true, -5846006549323611672548310800541650297682432884736) := by
  decide +kernel

theorem range6at448 : scan root 6 448 = (true, 4384504911992708754005842560409108333136948756480) := by
  decide +kernel

theorem range7at384 : scan root 7 384 = (true, -1461501637330902918542468240132541964545484128256) := by
  rw [scan, range6at384, show (384:ℕ) + 2^6 = 448 by decide, range6at448]
  decide

theorem range8at256 : scan root 8 256 = (true, -1461501637330902918617388436795489963028720386048) := by
  rw [scan, range7at256, show (256:ℕ) + 2^7 = 384 by decide, range7at384]
  decide

theorem range9at0 : scan root 9 0 = (true, -7307508186654514590834036571290444478103236378624) := by
  rw [scan, range8at0, show (0:ℕ) + 2^8 = 256 by decide, range8at256]
  decide

theorem range6at512 : scan root 6 512 = (true, -1281489264396291084476598976512) := by
  decide +kernel

theorem range6at576 : scan root 6 576 = (true, -8769009823985417508751527255483621277097070166016) := by
  decide +kernel

theorem range7at512 : scan root 7 512 = (true, -8769009823985417510033016519879912361573669142528) := by
  rw [scan, range6at512, show (512:ℕ) + 2^6 = 576 by decide, range6at576]
  decide

theorem range6at640 : scan root 6 640 = (true, 1461501637330902917814740911509300683799699390464) := by
  decide +kernel

theorem range6at704 : scan root 6 704 = (true, -4384504911992708754558176546870357683379361546240) := by
  decide +kernel

theorem range7at640 : scan root 7 640 = (true, -2923003274661805836743435635361056999579662155776) := by
  rw [scan, range6at640, show (640:ℕ) + 2^6 = 704 by decide, range6at704]
  decide

theorem range8at512 : scan root 8 512 = (true, -11692013098647223346776452155240969361153331298304) := by
  rw [scan, range7at512, show (512:ℕ) + 2^7 = 640 by decide, range7at640]
  decide

theorem range6at768 : scan root 6 768 = (true, 1759652951573752798898909347840) := by
  decide +kernel

theorem range6at832 : scan root 6 832 = (true, 2923003274661805835754194851001356628817919082496) := by
  decide +kernel

theorem range7at768 : scan root 7 768 = (true, 2923003274661805837513847802575109427716828430336) := by
  rw [scan, range6at768, show (768:ℕ) + 2^6 = 832 by decide, range6at832]
  decide

theorem range6at896 : scan root 6 896 = (true, 4384504911992708754471879802710502956523763793920) := by
  decide +kernel

theorem range6at960 : scan root 6 960 = (true, -5846006549323611672817680886200200391004981821440) := by
  decide +kernel

theorem range7at896 : scan root 7 896 = (true, -1461501637330902918345801083489697434481218027520) := by
  rw [scan, range6at896, show (896:ℕ) + 2^6 = 960 by decide, range6at960]
  decide

theorem range8at768 : scan root 8 768 = (true, 1461501637330902919168046719085411993235610402816) := by
  rw [scan, range7at768, show (768:ℕ) + 2^7 = 896 by decide, range7at896]
  decide

theorem range9at512 : scan root 9 512 = (true, -10230511461316320427608405436155557367917720895488) := by
  rw [scan, range8at512, show (512:ℕ) + 2^8 = 768 by decide, range8at768]
  decide

theorem range10at0 : scan root 10 0 = (true, -17538019647970835018442442007446001846020957274112) := by
  rw [scan, range9at0, show (0:ℕ) + 2^9 = 512 by decide, range9at512]
  decide

theorem range6at1024 : scan root 6 1024 = (true, -5846006549323611672817680886200200391004981821440) := by
  decide +kernel

theorem range6at1088 : scan root 6 1088 = (true, 4384504911992708754471879802710502956523763793920) := by
  decide +kernel

theorem range7at1024 : scan root 7 1024 = (true, -1461501637330902918345801083489697434481218027520) := by
  rw [scan, range6at1024, show (1024:ℕ) + 2^6 = 1088 by decide, range6at1088]
  decide

theorem range6at1152 : scan root 6 1152 = (true, 2923003274661805835754194851001356628817919082496) := by
  decide +kernel

theorem range6at1216 : scan root 6 1216 = (true, 1759652951573752798898909347840) := by
  decide +kernel

theorem range7at1152 : scan root 7 1152 = (true, 2923003274661805837513847802575109427716828430336) := by
  rw [scan, range6at1152, show (1152:ℕ) + 2^6 = 1216 by decide, range6at1216]
  decide

theorem range8at1024 : scan root 8 1024 = (true, 1461501637330902919168046719085411993235610402816) := by
  rw [scan, range7at1024, show (1024:ℕ) + 2^7 = 1152 by decide, range7at1152]
  decide

theorem range6at1280 : scan root 6 1280 = (true, -4384504911992708754558176546870357683379361546240) := by
  decide +kernel

theorem range6at1344 : scan root 6 1344 = (true, 1461501637330902917814740911509300683799699390464) := by
  decide +kernel

theorem range7at1280 : scan root 7 1280 = (true, -2923003274661805836743435635361056999579662155776) := by
  rw [scan, range6at1280, show (1280:ℕ) + 2^6 = 1344 by decide, range6at1344]
  decide

theorem range6at1408 : scan root 6 1408 = (true, -8769009823985417508751527255483621277097070166016) := by
  decide +kernel

theorem range6at1472 : scan root 6 1472 = (true, -1281489264396291084476598976512) := by
  decide +kernel

theorem range7at1408 : scan root 7 1408 = (true, -8769009823985417510033016519879912361573669142528) := by
  rw [scan, range6at1408, show (1408:ℕ) + 2^6 = 1472 by decide, range6at1472]
  decide

theorem range8at1280 : scan root 8 1280 = (true, -11692013098647223346776452155240969361153331298304) := by
  rw [scan, range7at1280, show (1280:ℕ) + 2^7 = 1408 by decide, range7at1408]
  decide

theorem range9at1024 : scan root 9 1024 = (true, -10230511461316320427608405436155557367917720895488) := by
  rw [scan, range8at1024, show (1024:ℕ) + 2^8 = 1280 by decide, range8at1280]
  decide

theorem range6at1536 : scan root 6 1536 = (true, 4384504911992708754005842560409108333136948756480) := by
  decide +kernel

theorem range6at1600 : scan root 6 1600 = (true, -5846006549323611672548310800541650297682432884736) := by
  decide +kernel

theorem range7at1536 : scan root 7 1536 = (true, -1461501637330902918542468240132541964545484128256) := by
  rw [scan, range6at1536, show (1536:ℕ) + 2^6 = 1600 by decide, range6at1600]
  decide

theorem range6at1664 : scan root 6 1664 = (true, -1461501637330902918057075203336412449787252572160) := by
  decide +kernel

theorem range6at1728 : scan root 6 1728 = (true, 1461501637330902917982155006673464451304016314368) := by
  decide +kernel

theorem range7at1664 : scan root 7 1664 = (true, -74920196662947998483236257792) := by
  rw [scan, range6at1664, show (1664:ℕ) + 2^6 = 1728 by decide, range6at1728]
  decide

theorem range8at1536 : scan root 8 1536 = (true, -1461501637330902918617388436795489963028720386048) := by
  rw [scan, range7at1536, show (1536:ℕ) + 2^7 = 1664 by decide, range7at1664]
  decide

theorem range6at1792 : scan root 6 1792 = (true, -7307508186654514590117961908937348763300726308864) := by
  decide +kernel

theorem range6at1856 : scan root 6 1856 = (true, 4384504911992708754141180451699719036457705275392) := by
  decide +kernel

theorem range7at1792 : scan root 7 1792 = (true, -2923003274661805835976781457237629726843021033472) := by
  rw [scan, range6at1792, show (1792:ℕ) + 2^6 = 1856 by decide, range6at1856]
  decide

theorem range6at1920 : scan root 6 1920 = (true, -4384504911992708755309245634192345427603458359296) := by
  decide +kernel

theorem range6at1984 : scan root 6 1984 = (true, 1461501637330902919069378956935020639371963400192) := by
  decide +kernel

theorem range7at1920 : scan root 7 1920 = (true, -2923003274661805836239866677257324788231494959104) := by
  rw [scan, range6at1920, show (1920:ℕ) + 2^6 = 1984 by decide, range6at1984]
  decide

theorem range8at1792 : scan root 8 1792 = (true, -5846006549323611672216648134494954515074515992576) := by
  rw [scan, range7at1792, show (1792:ℕ) + 2^7 = 1920 by decide, range7at1920]
  decide

theorem range9at1536 : scan root 9 1536 = (true, -7307508186654514590834036571290444478103236378624) := by
  rw [scan, range8at1536, show (1536:ℕ) + 2^8 = 1792 by decide, range8at1792]
  decide

theorem range10at1024 : scan root 10 1024 = (true, -17538019647970835018442442007446001846020957274112) := by
  rw [scan, range9at1024, show (1024:ℕ) + 2^9 = 1536 by decide, range9at1536]
  decide

theorem range11at0 : scan root 11 0 = (true, -35076039295941670036884884014892003692041914548224) := by
  rw [scan, range10at0, show (0:ℕ) + 2^10 = 1024 by decide, range10at1024]
  decide

end Chir
